param([switch]$FoundationsOnly)

$ErrorActionPreference = 'Stop'
function Read-Lean([string]$Name) {
    Get-Content -LiteralPath (Join-Path $PSScriptRoot $Name) -Raw -Encoding utf8
}
function Content-Only([string]$Source) {
    [regex]::Replace($Source, '(?m)^import [^\r\n]+\r?\n', '').Trim()
}
function Between([string]$Source, [string]$Start, [string]$End) {
    $index = $Source.IndexOf($Start, [StringComparison]::Ordinal)
    if ($index -lt 0) { throw "Missing $Start" }
    $stop = $Source.IndexOf($End, $index + $Start.Length, [StringComparison]::Ordinal)
    if ($stop -lt 0) { throw "Missing $End" }
    $Source.Substring($index, $stop - $index).TrimEnd()
}

$main = Read-Lean 'HierarchyMain.lean'
$finite = Read-Lean 'HierarchyFinite.lean'
$imports = [regex]::Matches($main, '(?m)^import Mathlib\.[^\r\n]+') | ForEach-Object { $_.Value }
$imports += 'import Mathlib.Data.Real.Archimedean', 'import Mathlib.Algebra.Order.Floor.Semiring',
    'import Mathlib.Order.Interval.Set.Disjoint'

$compress = ''; $lower = ''; $exact = ''
if (-not $FoundationsOnly) {
    $compress = Read-Lean 'HierarchyCompression.lean'
    $lower = Read-Lean 'HierarchyFlatLower.lean'
    $exact = Read-Lean 'HierarchyExactTwo.lean'
    $imports += [regex]::Matches(($compress + "`n" + $lower), '(?m)^import Mathlib\.[^\r\n]+') |
      ForEach-Object { $_.Value }
}
$header = @'
/-!
# Exact interval allocation at depth two

The online interval allocation problem of N. K. Vereshchagin has optimal
capacity two on the complete binary tree of depth two. The lower bound
comes from a three-client deletion argument followed by integer scaling.
Checked with Lean 4.19.0 and Mathlib v4.19.0.
-/
'@

$geomSections = @(
    (Between $finite 'def block' 'def options'),
    (Between $finite 'def Cell' 'theorem support_zero'),
    (Between $finite 'theorem scaled_end' 'theorem Supports.separate'),
    (Between $finite 'theorem supported_block' 'theorem supplied_option'),
    (Between $finite 'structure Request' 'def Position.request'),
    (Between $finite 'def Request.precedes' 'structure Match'),
    (Between $finite 'structure Local' 'theorem Match.advance')
)
$geom = "open Set`n`nnamespace ResourceHierarchy.FiniteGame`n`n" +
    ($geomSections -join "`n`n") + "`n`nend ResourceHierarchy.FiniteGame"

$body = @(
    (Between $main 'open Finset Set' 'theorem layer_mass') + "`n`nend ResourceHierarchy",
    (Content-Only (Read-Lean 'HierarchyUpperTwo.lean')),
    (Content-Only (Read-Lean 'HierarchyFlat.lean')),
    $geom,
    (Content-Only (Read-Lean 'HierarchyFlatBridge.lean')),
    (Content-Only (Read-Lean 'HierarchyExactConsequence.lean'))
)
if (-not $FoundationsOnly) {
    $body += @((Content-Only $compress), (Content-Only $lower), (Content-Only $exact))
}
$content = (($imports | Select-Object -Unique) -join "`n") + "`n`n" + $header + "`n`n" + ($body -join "`n`n") + "`n"
[IO.File]::WriteAllText((Join-Path $PSScriptRoot 'ResourceHierarchyDepthTwo.lean'), $content)
