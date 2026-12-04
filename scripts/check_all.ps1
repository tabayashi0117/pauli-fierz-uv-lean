<#
.SYNOPSIS
    Build and verify pauli-fierz-uv-lean (Papers I & II).
.DESCRIPTION
    1. Runs `lake build` inside the repository/worktree root.
    2. Scans all .lean source files for forbidden keywords (sorry, admit, axiom,
       native_decide, implemented_by, extern, unsafe, opaque, skipKernelTC,
       ofReduceBool).
    3. Scans repository files for accidental absolute local home paths.
    4. Runs `lake env lean PauliFierzUV/Axioms.lean` to verify all declarations
       depend only on [propext, Classical.choice, Quot.sound].
    5. Prints exact file, line, sorry, and declaration counts.
.PARAMETER AllowSorry
    Statement-development mode: still forbids all non-sorry keywords and
    absolute local paths, reports sorry count, and fails if any non-standard
    axiom other than sorryAx is introduced. Default is strict ($false).
.PARAMETER SkipBuild
    Skip running `lake build` (assumes oleans are already up to date).
#>
[CmdletBinding()]
param(
    [switch]$AllowSorry,
    [switch]$SkipBuild
)

$ErrorActionPreference = "Stop"
$repoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path
$failed = $false

Push-Location $repoRoot
try {
    $branch = (git rev-parse --abbrev-ref HEAD 2>$null)
    $commit = (git rev-parse --short HEAD 2>$null)
    Write-Host "=== pauli-fierz-uv-lean verification ==="
    Write-Host "Root   : $repoRoot"
    Write-Host "Branch : $branch ($commit)"
    Write-Host "Mode   : $(if ($AllowSorry) { 'ALLOW-SORRY' } else { 'STRICT (0 sorry)' })"
    Write-Host ""

    # 1. Build
    if (-not $SkipBuild) {
        Write-Host "[1/4] Running lake build..."
        & lake build
        if ($LASTEXITCODE -ne 0) {
            Write-Error "lake build failed with exit code $LASTEXITCODE"
            exit 1
        }
        Write-Host "  OK: lake build succeeded."
    } else {
        Write-Host "[1/4] Skipping lake build (-SkipBuild)."
    }

    # Gather .lean files without ever traversing .lake or .git
    $allLeanFiles = @()
    $rootLean = Join-Path $repoRoot "PauliFierzUV.lean"
    if (Test-Path $rootLean) {
        $allLeanFiles += Get-Item $rootLean
    }
    $libDir = Join-Path $repoRoot "PauliFierzUV"
    if (Test-Path $libDir) {
        $allLeanFiles += Get-ChildItem -Path $libDir -Recurse -File -Filter "*.lean"
    }
    $axiomsPath = (Resolve-Path (Join-Path $repoRoot "PauliFierzUV\Axioms.lean")).Path
    $srcLeanFiles = @($allLeanFiles | Where-Object { $_.FullName -ne $axiomsPath })

    # Metrics: files and lines
    $srcLineCount = 0
    foreach ($f in $srcLeanFiles) {
        $srcLineCount += ([System.IO.File]::ReadAllLines($f.FullName)).Length
    }
    $axiomsLineCount = ([System.IO.File]::ReadAllLines($axiomsPath)).Length
    $totalLineCount = $srcLineCount + $axiomsLineCount

    # 2. Forbidden keywords scan
    Write-Host "[2/4] Scanning .lean sources for forbidden keywords..."
    $alwaysForbiddenPattern = '\b(admit|axiom|native_decide|implemented_by|extern|unsafe|opaque|skipKernelTC|ofReduceBool)\b'
    $sorryPattern = '\b(sorry|sorryAx)\b'

    $alwaysHits = @()
    if ($srcLeanFiles.Count -gt 0) {
        $alwaysHits = @($srcLeanFiles | Select-String -Pattern $alwaysForbiddenPattern -CaseSensitive -Encoding UTF8)
    }
    $axiomsHardPattern = '\b(admit|native_decide|implemented_by|extern|unsafe|opaque|skipKernelTC|ofReduceBool)\b|^\s*(private\s+)?axiom\s'
    $axiomsHits = @(Select-String -Path $axiomsPath -Pattern $axiomsHardPattern -CaseSensitive -Encoding UTF8)

    $sorryMatches = @()
    if ($srcLeanFiles.Count -gt 0) {
        $sorryMatches = @($srcLeanFiles | Select-String -Pattern $sorryPattern -CaseSensitive -AllMatches -Encoding UTF8)
    }
    $sorryCount = 0
    foreach ($m in $sorryMatches) {
        $sorryCount += $m.Matches.Count
    }

    if ($alwaysHits.Count -gt 0 -or $axiomsHits.Count -gt 0) {
        Write-Host "  FAIL: Forbidden keyword(s) found:" -ForegroundColor Red
        foreach ($h in ($alwaysHits + $axiomsHits)) {
            $rel = $h.Path.Substring($repoRoot.Length + 1)
            Write-Host ("    {0}:{1}: {2}" -f $rel, $h.LineNumber, $h.Line.Trim()) -ForegroundColor Red
        }
        $failed = $true
    } elseif ((-not $AllowSorry) -and ($sorryCount -gt 0)) {
        Write-Host "  FAIL: $sorryCount sorry occurrence(s) found in strict mode:" -ForegroundColor Red
        foreach ($h in $sorryMatches) {
            $rel = $h.Path.Substring($repoRoot.Length + 1)
            Write-Host ("    {0}:{1}: {2}" -f $rel, $h.LineNumber, $h.Line.Trim()) -ForegroundColor Red
        }
        $failed = $true
    } else {
        Write-Host "  OK: 0 forbidden keywords (sorry count: $sorryCount)."
    }

    # 3. Generic local absolute home-path hygiene check
    Write-Host "[3/4] Checking for accidental absolute local home paths..."
    $homePathPattern = '[A-Za-z]:[/\\]Users[/\\]|/Users/[^/\s]+/|/home/[^/\s]+/'
    $selfPath = (Resolve-Path $MyInvocation.MyCommand.Path).Path

    $scanFiles = @()
    $topEntries = Get-ChildItem -Path $repoRoot -Force | Where-Object { $_.Name -notin @('.lake', '.git') }
    foreach ($entry in $topEntries) {
        if ($entry.PSIsContainer) {
            $scanFiles += Get-ChildItem -Path $entry.FullName -Recurse -File
        } else {
            $scanFiles += $entry
        }
    }
    $scanFiles = @($scanFiles | Where-Object { $_.FullName -ne $selfPath })

    $pathHits = @()
    if ($scanFiles.Count -gt 0) {
        $pathHits = @($scanFiles | Select-String -Pattern $homePathPattern -Encoding UTF8)
    }

    if ($pathHits.Count -gt 0) {
        Write-Host "  FAIL: Local absolute path(s) found:" -ForegroundColor Red
        foreach ($h in $pathHits) {
            $rel = $h.Path.Substring($repoRoot.Length + 1)
            Write-Host ("    {0}:{1}: {2}" -f $rel, $h.LineNumber, $h.Line.Trim()) -ForegroundColor Red
        }
        $failed = $true
    } else {
        Write-Host "  OK: 0 local home paths across $($scanFiles.Count) files."
    }

    # 4. Axioms check
    Write-Host "[4/4] Running lake env lean PauliFierzUV/Axioms.lean..."
    $prevEap = $ErrorActionPreference
    $ErrorActionPreference = "Continue"
    $axOut = & lake env lean PauliFierzUV/Axioms.lean 2>&1
    $axCode = $LASTEXITCODE
    $ErrorActionPreference = $prevEap

    $axLines = @($axOut | ForEach-Object { $_.ToString() })
    $axText = ($axLines -join "`n")
    $depMatches = [regex]::Matches($axText, "(?s)'[^']+'\s+depends on axioms:\s*(\[[^\]]*\])")
    $rawDepCount = ([regex]::Matches($axText, "depends on axioms:")).Count
    $depLists = @($depMatches | ForEach-Object { ($_.Groups[1].Value -replace '\s+', ' ').Trim() })
    $noDepCount = ([regex]::Matches($axText, "'[^']+'\s+does not depend on any axioms")).Count
    $okLine = ($axLines | Where-Object { $_ -match "^OK:\s*(\d+)\s+declarations" } | Select-Object -First 1)
    $declCount = "unknown"
    if ($okLine -and ($okLine -match "^OK:\s*(\d+)\s+declarations")) {
        $declCount = $Matches[1]
    }

    if ($depLists.Count -gt 0) {
        $groups = $depLists | Group-Object | Sort-Object Name
        foreach ($g in $groups) {
            Write-Host ("  #print axioms: {0,4} x {1}" -f $g.Count, $g.Name)
        }
    }
    if ($noDepCount -gt 0) {
        Write-Host ("  #print axioms: {0,4} x [] (no axioms)" -f $noDepCount)
    }

    $stdPattern = '^\[(propext|Classical\.choice|Quot\.sound)(,\s*(propext|Classical\.choice|Quot\.sound))*\]$'
    $stdPlusSorryPattern = '^\[(propext|Classical\.choice|Quot\.sound|sorryAx)(,\s*(propext|Classical\.choice|Quot\.sound|sorryAx))*\]$'
    $unexpectedDep = @($depLists | Where-Object {
        if ($AllowSorry) { $_ -notmatch $stdPlusSorryPattern } else { $_ -notmatch $stdPattern }
    })
    if ($depLists.Count -ne $rawDepCount) {
        Write-Host ("  FAIL: Parsed {0} of {1} 'depends on axioms:' entries!" -f $depLists.Count, $rawDepCount) -ForegroundColor Red
        $failed = $true
    }

    if ($axCode -ne 0) {
        if ($AllowSorry) {
            $nonStdText = ($axLines -join "`n")
            $bracketMatches = [regex]::Matches($nonStdText, '#\[([^\]]*)\]')
            $hasBadNonSorry = ($bracketMatches.Count -eq 0)
            foreach ($bm in $bracketMatches) {
                $inner = $bm.Groups[1].Value.Trim()
                $parts = @($inner -split ',' | ForEach-Object { $_.Trim() } | Where-Object { $_ -ne '' })
                foreach ($p in $parts) {
                    if ($p -ne 'sorryAx') { $hasBadNonSorry = $true }
                }
            }
            if ($hasBadNonSorry) {
                Write-Host "  FAIL: Non-sorryAx error or non-standard axioms detected!" -ForegroundColor Red
                $axLines | ForEach-Object { Write-Host "    $_" -ForegroundColor Red }
                $failed = $true
            } else {
                Write-Host "  WARN (AllowSorry): Axioms.lean reported only sorryAx." -ForegroundColor Yellow
            }
        } else {
            Write-Host "  FAIL: Axioms.lean exited with code $axCode" -ForegroundColor Red
            $axLines | Where-Object { $_ -notmatch "depends on axioms:" } | ForEach-Object { Write-Host "    $_" -ForegroundColor Red }
            $failed = $true
        }
    } elseif ($unexpectedDep.Count -gt 0) {
        Write-Host "  FAIL: Unexpected axioms in #print axioms output:" -ForegroundColor Red
        $unexpectedDep | ForEach-Object { Write-Host "    $_" -ForegroundColor Red }
        $failed = $true
    } elseif (-not $okLine) {
        Write-Host "  FAIL: Axioms.lean did not emit expected OK summary line." -ForegroundColor Red
        $failed = $true
    } else {
        Write-Host "  $okLine"
    }

    # Summary
    Write-Host ""
    Write-Host "=== Summary (pauli-fierz-uv-lean) ==="
    Write-Host "  Branch / Commit : $branch / $commit"
    Write-Host "  Lean files      : $($srcLeanFiles.Count) library (+1 Axioms.lean = $($allLeanFiles.Count))"
    Write-Host "  Lean lines      : $srcLineCount library (+$axiomsLineCount Axioms.lean = $totalLineCount)"
    Write-Host "  sorry count     : $sorryCount"
    Write-Host "  Declarations    : $declCount"
    Write-Host "  Result          : $(if ($failed) { 'FAIL' } else { 'PASS' })"

    if ($failed) {
        exit 1
    }
} finally {
    Pop-Location
}
