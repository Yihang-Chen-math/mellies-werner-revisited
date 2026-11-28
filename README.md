# Repairing the Melliès–Werner normalisation proof for Pure Type Systems

[English](#english) · [中文](#中文)

## English

In 1996 Paul-André Melliès and Benjamin Werner proposed a "generic" proof of strong normalisation for Pure Type Systems. The idea is that, if a PTS has a realisability model of a particular kind, built from Λ-sets, then all of its well-typed terms are strongly normalising. The paper appeared at TYPES'96 (LNCS 1512, 1998); the long version is INRIA RR-3548. It handles System F, the Calculus of Constructions and ECC with one argument, and that is what makes it attractive.

Unfortunately the proof has holes, several of which are pointed out in Chris Casinghino's survey of normalisation proofs for CC ([arXiv:2210.11240](https://arxiv.org/abs/2210.11240), Section 7). This repository contains a repaired version of the argument and a complete formalisation in Rocq. The formalisation also covers the step from the paper's labeled terms back to ordinary PTS.

### How this was made

This repository was produced with the assistance of Claude, an AI model made by Anthropic. Most of the Rocq development and of the notes were written by Claude, working under my direction. The results have not yet been checked independently. I will check them myself and ask experts to review them before writing anything up for publication.

### What was wrong, and what changed

Four places needed work.

**The product lemma (Lemma 6).** The proof builds an element of a product by choosing a distinguished carrier in every fibre. But the paper also puts relations on carriers, and nothing forces those choices to respect them, so the function built this way need not lie in the product at all. It turns out that the generic theorem never uses this lemma; only the verification of concrete models does. There a weaker statement is enough: a product of saturated Λ-sets is saturated as soon as it is non-empty. In the ECC model, proving non-emptiness takes real work, and that is exactly where the gap would have caused trouble.

**The β-lemmas (Lemmas 7, 10 and 11).** These are stated without saying when the two sides are defined, and the natural way of adding that information is circular. We state them in one direction only: if the left-hand side is defined, then so is the right-hand side, and the two agree. With no typing hypotheses, the circle is gone.

**The λ case of the self-realisation lemma (Lemma 12).** The paper's notion of saturation says nothing about an application whose labels differ from those of the λ-abstraction it is applied to. We use Girard's reducibility candidates instead of the paper's saturated sets, which takes care of this.

**Section 7, from labeled terms back to ordinary PTS.** The paper assumes uniqueness of types here (p. 27), an assumption that Casinghino's account leaves out.
- Without it, the paper's Lemma 15 is false, and we give a counterexample.
- However, the proof of Theorem 4 only ever applies Lemma 15 to types, and for types the lemma holds in every PTS. So the assumption can simply be dropped.
- The paper also gives no proof of Corollary 2. We supply the simulation lemma it needs.

The complete list of changes to the paper's conditions is in [mw-proof/README.md](mw-proof/README.md) (in Chinese).

### What is proved

Everything below is checked by Rocq 9, with no `Admitted` and no axioms of our own:
- the repaired generic theorem (`typed_SN` in `Generic.v`);
- models for System F, for CC, for ECC with three universes, and for ECC with all universe levels;
- the lifting to ordinary PTS, for every PTS (`unlabeled_SN` in `Lift.v`);
- as end results (`Final.v`), β-strong normalisation of ordinary System F, of CC and of ECC with all universe levels. The same holds for a small non-functional PTS in which uniqueness of types fails, and the paper's own argument does not reach that system.

"ECC" here means the PTS version used in the paper:
- the sorts are `*, □1, □2, …`;
- the axioms are `* : □1` and `□i : □(i+1)`;
- the rules are `(s, *, *)`, `(*, □k, □k)` and `(□j, □k, □max(j,k))`.

There are no Σ-types and no cumulativity.

### The ECC model

The model for full ECC (`ModelECCw.v`) was the hardest part, and probably the most interesting one.

Melliès and Werner's own ECC model avoids inaccessible cardinals by organising Λ-sets into levels; it is in that model that the gap in the product lemma really matters. Our model lives in a single Rocq universe, rather than one universe per level. It rests on three ideas:
- **Skeletons.** A type at level n is described by a skeleton that records only its level-n structure. Anything that depends on lower levels is erased into one fixed type of lower-level values, so no induction-recursion is needed.
- **Relations.** There is one relation index per level. At its own level, two Λ-sets are related exactly when they have the same skeleton. This keeps families of level-n types uniform enough for their products to exist.
- **Canonical points.** Products are non-empty because every Λ-set in the model has canonical points, and canonical points are related to each other at every index.

The earlier treatments of ECC that we know of interpret the universes with inaccessible cardinals or Grothendieck universes. They are Barras's Coq development (2010) and the proof by Grégoire and Sacchini (2010). We have not found a formal treatment that avoids them.

### Building

You need Rocq 9 and its standard library. We tested with Rocq 9.3.0.

```
cd mw-rocq
make               # about 5 seconds
make assumptions   # lists the axioms that the main theorems depend on
```

The axioms all come from Rocq's standard library:
- excluded middle;
- functional extensionality;
- propositional extensionality, used only by the CC and three-universe ECC models;
- definite and indefinite description.

The proofs are therefore classical.

### Things to keep in mind

- What is proved is the repaired theorem. It is not the paper's statement word for word.
- Our CC and ECC models are not the ones in the paper; they are organised by skeletons rather than by levels. The paper's own ECC model is only analysed on paper, in `mw-proof/07-cc-model.md` (Section 7.3).
- A machine check certifies proofs relative to the definitions, so the definitions deserve a careful look. They are short:
  - in `Syntax.v`: terms, tight β-reduction, SN and the labeled typing rules;
  - in `Lift.v`: the ordinary PTS (`utyp`, `ustep`, `USN`).
- None of this has been peer-reviewed. Comments and corrections are very welcome.

### Layout

- `mw-rocq/`: the Rocq development. Its README gives an overview (in Chinese).
- `mw-proof/`: the repaired proof written out in prose, in Chinese. File 08 compares it with the 1996 text, page by page.
- `lit/`: notes from the literature search, in Chinese.

## 中文

1996 年，Paul-André Melliès 和 Benjamin Werner 给出了一个纯类型系统（PTS）强正规化的"通用"证明：只要某个 PTS 有一个满足若干条件的可实现性模型（用 Λ-集搭起来），它的良类型项就都强正规化。论文发表在 TYPES'96（LNCS 1512，1998），长版本是 INRIA 技术报告 RR-3548。这个证明好就好在 System F、构造演算（CC）和 ECC 可以一次性处理。

可惜证明里有漏洞。Chris Casinghino 在综述 [arXiv:2210.11240](https://arxiv.org/abs/2210.11240) 的第 7 节指出了其中几处。这个仓库给出了修补后的证明，以及完整的 Rocq 形式化，从带标签的项回到普通 PTS 的那一步也包括在内。

### 关于本项目的完成方式

本仓库是在 Anthropic 公司的 AI 模型 Claude 的辅助下完成的：Rocq 形式化和笔记的大部分内容由 Claude 在我的指导下写成。这些结果还没有经过独立检验。我会先自己检查，再请专家审阅，之后才会考虑整理成论文发表。

### 原文哪里有问题，我们怎么改的

一共有四处要处理。

**乘积引理（引理 6）。** 原文构造乘积里的元素时，在每根纤维上取一个特选载体。可是原文在载体上还定义了关系，这些选择未必和关系相容，这样拼出来的函数可能根本不在乘积里。其实通用定理本身用不到这个引理，只有验证具体模型时才用到；而在那里，弱一点的说法就够了：饱和 Λ-集的乘积只要非空，就是饱和的。在 ECC 的模型里，非空性要花真功夫去证，漏洞也正是在这里起作用。

**β-引理（引理 7、10、11）。** 原文没有说清楚等式两边什么时候有定义，而最自然的补法会陷入循环论证。我们只陈述一个方向：左边有定义，右边就有定义，并且两边相等；同时不带任何类型前提。循环就此打破。

**自实现引理（引理 12）的 λ 情形。** 原文的"饱和"管不到这样的应用：它的标签和被应用的 λ 的标签不一致。改用 Girard 的 CR 候选来代替原文的饱和集，这个问题就解决了。

**第 7 节：从带标签的项回到普通 PTS。** 这一节假设了类型唯一性（原文第 27 页），Casinghino 的转述漏掉了这个假设。
- 没有这个假设，原文的引理 15 是错的，我们给出了反例。
- 不过，定理 4 的证明只在"类型"上用到引理 15，而对类型来说，这个引理在任何 PTS 里都成立。所以这个假设可以直接去掉。
- 另外，原文没有给出推论 2 的证明，我们补上了它需要的模拟引理。

对原文条件的全部改动列在 [mw-proof/README.md](mw-proof/README.md) 里。

### 证明了什么

下面这些都由 Rocq 9 检查过，没有 `Admitted`，也没有我们自己加的公理：
- 修补后的通用定理（`Generic.v` 里的 `typed_SN`）；
- System F、CC、三层宇宙的 ECC，以及包含所有层的完整 ECC 的模型；
- 对任意 PTS 成立的提升定理（`Lift.v` 里的 `unlabeled_SN`）；
- 最终结论（`Final.v`）：普通 System F、CC 和完整 ECC 都在 β 下强正规化。另外还有一个小的非函数式 PTS，它不满足类型唯一性，原文的论证覆盖不到它，结论对它同样成立。

这里的 ECC 指原文使用的 PTS 版本：
- sort 是 `*, □1, □2, …`；
- 公理是 `* : □1` 和 `□i : □(i+1)`；
- 规则是 `(s, *, *)`、`(*, □k, □k)` 和 `(□j, □k, □max(j,k))`。

不含 Σ 类型，也没有累积性。

### ECC 的模型

完整 ECC 的模型（`ModelECCw.v`）是整个工作里最难的部分，大概也是最有意思的部分。

Melliès 和 Werner 自己的 ECC 模型把 Λ-集按"层"组织起来，借此避开不可达基数；乘积引理的漏洞恰恰在那个模型里真正起作用。我们的模型只用一个 Rocq 宇宙，不必每层占用一个宇宙。思路有三点：
- **骨架。** 第 n 层的类型用一个"骨架"来描述，骨架只记录第 n 层本身的结构。凡是依赖更低层的部分，都擦除到一个固定的"低层值"类型里，所以用不着归纳-递归。
- **关系。** 每一层对应一个关系指标。在它自己那一层上，两个 Λ-集相关，当且仅当它们骨架相同。这保证了第 n 层的类型族足够整齐，乘积才构造得出来。
- **规范点。** 模型里的每个 Λ-集都有规范点，而任意两个规范点在每个指标上都相关，乘积因此非空。

我们知道的此前关于 ECC 的工作，用的都是不可达基数或 Grothendieck 宇宙，包括 Barras 的 Coq 形式化（2010）和 Grégoire、Sacchini 的证明（2010）。避开它们的形式化，我们还没有找到。

### 编译

需要 Rocq 9 和它的标准库，我们用 Rocq 9.3.0 测试过。

```
cd mw-rocq
make               # 大约 5 秒
make assumptions   # 列出主要定理依赖的公理
```

用到的公理都来自 Rocq 标准库：
- 排中律；
- 函数外延性；
- 命题外延性，只有 CC 和三层 ECC 的模型用到；
- 确定描述和不定描述。

所以这些证明是经典的。

### 需要注意的地方

- 证明的是修补后的定理，和原文的陈述并不逐字相同。
- 我们的 CC 和 ECC 模型不是原文里的那两个：它们按骨架组织，而不是按层。原文自己的 ECC 模型只在纸面上分析过，见 `mw-proof/07-cc-model.md` 第 7.3 节。
- 机器检查只能保证证明相对于定义是对的，所以定义本身值得仔细看一遍。它们都不长：
  - `Syntax.v` 里的项、紧 β 约化、强正规化和带标签的类型规则；
  - `Lift.v` 里的普通 PTS（`utyp`、`ustep`、`USN`）。
- 这些工作还没有经过同行评审，欢迎指正。

### 目录

- `mw-rocq/`：Rocq 形式化，概览见其中的 README。
- `mw-proof/`：用文字写出的修补后的证明。其中第 08 篇把它和 1996 年的原文逐页对照。
- `lit/`：文献调研的笔记。

## References / 参考文献

- P.-A. Melliès, B. Werner. *A generic normalisation proof for pure type systems.* TYPES'96, LNCS 1512, 1998. INRIA RR-3548. The 1996 text is available at <https://www.irif.fr/~mellies/papers/pts.pdf>.
- C. Casinghino. *Strong normalization for the Calculus of Constructions.* [arXiv:2210.11240](https://arxiv.org/abs/2210.11240).
- V. Siles, H. Herbelin. *Pure Type System conversion is always typable.* Journal of Functional Programming 22(2), 2012.
- B. Grégoire, J. L. Sacchini. *On strong normalization of the Calculus of Constructions with type-based termination.* LPAR 2010.
- B. Barras. *Sets in Coq, Coq in Sets.* Journal of Formalized Reasoning 3(1), 2010.
