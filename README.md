# Linear size circuits for the Dutch national flag problem

## Original statement

There is a constant $c$ such that for every $n\ge 0$ one circuit of at most $cn$ gates sorts every length $n$ word over $0<1<2$. If the counts are $a,b,d$, the output is $0^a1^b2^d$.

## Source or original work

Kenneth W. Regan describes the counting construction in his essay and cites it on Open Problem Garden.

## Definitions and assumptions

At each length a fixed circuit has ternary inputs and one output wire per position. A gate applies any binary operation on trits to two input or earlier gate wires. A missing wire supplies zero. Wires can be used repeatedly. Size counts gates.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Linear-size circuits for stable ternary sorting?

https://web.archive.org/web/20250125092255id_/http://www.openproblemgarden.org/op/linear_size_circuits_for_stable_0_1_2_sorting

File SHA-256: 8ce5e83ecbde882ba832882fa55fe1ba32b72b956a5e7285a527c4f2cdc0bb6f

Open Problem Garden, node 474, Discussion, Dutch National Flag Problem

By contrast sorting $ 0 < 1 < 2 $, called the "Dutch National Flag Problem", has $ O(n) $-size circuits by counting.
