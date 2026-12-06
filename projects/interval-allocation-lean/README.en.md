# Resource allocation in a hierarchical structure

How much memory should two departments set aside if either could grow tomorrow? In Nikolay Vereshchagin’s problem, departments have teams of their own. Each needs a contiguous block of memory. Requests can grow, and a department keeps everything it has already received. Even if enough memory is free in total, it can be split into pieces too small for the next request. [Original problem, in Russian](https://logic.math.msu.ru/nkv/students/) · [Русская версия](README.md)

**What I could prove.** Take two departments with two teams each and a total request budget of one unit. A pool of exactly **two units** can handle every sequence of requests. Any smaller pool can fail. Lean 4 checks both statements. The general growth rate with tree depth remains open. [Depth-two proof](lean/ResourceHierarchyDepthTwo.lean)

**What I could measure.** Vereshchagin asked for estimates within one unit for depths 2 through 1000. My table gives bounds at all 999 depths. They meet his target at three depths. The estimates are 2 exactly at depth 2, 2.5 ± 0.5 at depth 3, and 3 ± 1 at depth 4. [Data](RESULTS.csv) · [Correspondence, in Russian](docs/author-feedback.md)

I’m a master’s student in economics at SPbPU. I used AI to help develop proofs, write code and check the data. I compare the scope of this project to the research component of a master’s thesis. [AI disclosure](AI_DISCLOSURE.md) · [Mathematical report](RESEARCH_REPORT.md) · [Reproduction instructions](METHODOLOGY.md)
