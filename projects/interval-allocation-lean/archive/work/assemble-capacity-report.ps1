$ErrorActionPreference = 'Stop'
function Read-Section([string]$name) {
    (Get-Content -LiteralPath (Join-Path $PSScriptRoot $name) -Encoding utf8 -Raw).Trim()
}
$two = Read-Section 'hierarchy-exact-two.md'
$two = $two.Replace('Две из них — дети одной вершины первого уровня, а третья — её сестра.',
    'Обозначим детей корня через P и Q. В качестве получателей берём вершину Q и обоих детей P.')
$four = Read-Section 'hierarchy-four-upper.md'
$front = Read-Section 'hierarchy-table-front.md'
$depthThreeStart = $front.IndexOf('## Верхняя граница для глубины 3', [StringComparison]::Ordinal)
if ($depthThreeStart -lt 0) { throw 'Missing depth-three section' }
if ($four.Contains('(2\le c_4\le4)')) {
    $four = $four.Replace('((0,2))','\((0,2)\)')
    $four = [regex]::Replace($four, '(?<![\\(])\((2\\le c_4\\le4|c_4|1/2|1/4|A,B,C,D|A,D|AB|CD|BC|XY|A|B|C|D|H|X|Y|\\square)\)(?![\\)])', '\($1\)')
    $four = $four.Replace('полуинтервал длины','открытый интервал длины')
}
$sections = @(
    $front.Substring(0, $depthThreeStart).TrimEnd(),
    $two,
    $front.Substring($depthThreeStart),
    $four,
    (Read-Section 'grid-audit-current.md'),
    (Read-Section 'hierarchy-thresholds-current.md'),
    (Read-Section 'hierarchy-table-end.md')
)
$out = Join-Path (Split-Path $PSScriptRoot) 'outputs\resource-hierarchy-research.md'
[IO.File]::WriteAllText($out, ($sections -join "`n`n") + "`n")
