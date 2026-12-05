# I wrote to the author of an open problem. What could I prove with AI?

I sent Nikolay Vereshchagin a report and a Lean proof for his open problem on memory allocation. He is a professor at Moscow State University, a member of Academia Europaea and the recipient of the Russian Academy of Sciences’ 2024 Kolmogorov Prize. He asked which statement I considered new and whether I could give values accurate to within one unit for depths 2 through 1000. [Background and correspondence, in Russian](docs/author-feedback.md)

**At depth 2, the exact answer is 2.** I give reproducible bounds at all 999 depths. They meet the requested accuracy at depths 2, 3 and 4. The general growth rate remains open. [Lean proof](lean/ResourceHierarchyDepthTwo.lean) · [Dataset](RESULTS.csv) · [Русская версия](README.md)

## Why a capacity of two matters

Think of two departments with two teams each. Each team needs a contiguous memory interval. Requests grow, previous grants are permanent, and siblings must have disjoint holdings. Their requests sum to at most their parent’s request.

For a root request of one, two units suffice. Give each department one unit and let its teams grow from opposite ends. The harder part is proving that any smaller pool can fail. Lean 4 checks both directions. [Original problem, pp. 2–3](https://logic.math.msu.ru/wp-content/uploads/Vereschagin_Tasks_on_Algorithms.pdf#page=2) · [Mathematical report](RESEARCH_REPORT.md)

## What I could certify

At depth 4, my interval $[2,4]$ guarantees that 3 is within one unit of the optimum. At depth 5, $[2,6]$ only guarantees an error of two. For any fixed finite binary tree, I give a written argument for approximating the optimum to arbitrary precision. Lean verifies the rounding step. [Claim register](PROVEN.md) · [Rounding proof](lean/HierarchyGridRoundingProof.lean)

Before publication I requested a fresh CSV. The generator produced smaller upper bounds in 990 rows. I kept both versions and included a check that reproduces the current file byte for byte. [Audit](METHODOLOGY.md) · [Historical CSV](archive/outputs/vereshchagin/results.csv)

## Reproduce my results

Run the commands in the project directory, `projects/interval-allocation-lean`, alongside this README. The CSV check requires Python 3 and Node.js.

~~~sh
python verification/check_results.py
~~~

With Elan installed, these commands check the exact depth-two theorem with the pinned dependencies.

~~~sh
lake exe cache get
lake env lean lean/ResourceHierarchyDepthTwo.lean
~~~

I’m Artur, a master’s student in economics at Peter the Great St Petersburg Polytechnic University. I chose the problem and set the accuracy criterion. An AI assistant helped develop arguments, write code and run checks. [Correspondence](docs/author-feedback.md) · [AI disclosure](AI_DISCLOSURE.md) · [Unsuccessful approaches](FAILED.md)
