$ErrorActionPreference = 'Stop'
$workspace = Split-Path -Parent $PSScriptRoot
$modules = @('HierarchyMain', 'HierarchyUpperTwo', 'HierarchyDepth', 'HierarchyGrid',
    'HierarchyLowerThreeHalves', 'HierarchySummary')

$sources = $modules | ForEach-Object {
    Get-Content -LiteralPath (Join-Path $PSScriptRoot "$_.lean") -Raw -Encoding utf8
}
$imports = $sources | ForEach-Object {
    [regex]::Matches($_, '(?m)^import Mathlib\.[^\r\n]+') | ForEach-Object { $_.Value }
} | Select-Object -Unique
$bodies = $sources | ForEach-Object { [regex]::Replace($_, '(?m)^import [^\r\n]+\r?\n', '').Trim() }
$header = @'
/-!
# Hierarchical space allocation

Online interval allocation for the complete binary tree, after N. K. Vereshchagin.
The proof uses Lean 4.19.0 and Mathlib v4.19.0.
-/
'@
$content = ($imports -join "`n") + "`n`n" + $header + "`n`n" + ($bodies -join "`n`n") + "`n"
[IO.File]::WriteAllText((Join-Path $workspace 'work\ResourceHierarchy.lean'), $content)
