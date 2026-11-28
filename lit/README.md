# 文献调研：有没有人修补或形式化过 Melliès–Werner？（2026-11-27，第一轮）

（原始数据和论文 PDF 涉及版权，没有放进仓库。）

M–W：*A generic normalisation proof for pure type systems*，TYPES'96，LNCS 1512，1998，DOI 10.1007/BFb0097796。

## 用了什么

- **OpenAlex**：被引用 23 次。漏掉了 Casinghino 2022，说明它不全。
- **Semantic Scholar**：被引用 31 次，其中 15 篇是 OpenAlex 没有的。两边合并去重后约 38 篇。
- **全文筛查**：能免费下载的 10 篇，用脚本抽出正文里引用 M–W 的原句。
- **TheoremSearch**：用我们的 4 个关键引理去搜，结果相似度都在 0.6–0.75，没有相关结果。
- **GitHub**：查了 coq-in-coq、rocq-archive/pts、sstucki/pts-agda 三个仓库。

## 结论（目前为止）

**没有发现任何修补或形式化 M–W 通用定理的工作。** 但还有一批重要文献没看到全文，见下文"还没看的"，所以这个结论还不能下死。

已经看过全文的 10 篇：

| 论文 | 怎么引用 M–W |
|---|---|
| Casinghino 2022（arXiv 2210.11240） | 唯一指出 M–W 有技术问题的一篇，"several technical problems"，第 7 节 |
| Werner 2006（LMCS，证明无关的类型论） | 猜想他的新系统强正规化，说可以按 Altenkirch 和 M–W 的饱和 Λ-集方法证明，但没有证 |
| Siles–Herbelin 2012（JFP） | 提到 M–W 用过"给应用加标注"的技巧，他们改造来用，与强正规化无关 |
| Dowek 2015/2017（λΠ 模理论） | 举 M–W 作为"分层模型"的例子 |
| Felicissimo 2022/2023、Grienenberger 2022、Luo 2005、Dowek–Miquel 2023 | 只是顺带引用 |

代码仓库：
- coq-in-coq（Barras 1997）：只证了 CC 的强正规化（`str_norm`）。
- rocq-archive/pts（Barras）：通用 PTS，但强正规化是**假设**，没有证明。
- sstucki/pts-agda：没有强正规化。

## 还没看的（按重要性排序）

**HAL 上的**：网站有反爬虫验证，需要在浏览器里手动下载。

1. **Lasson 2012 博士论文**《Réalisabilité et paramétricité dans les systèmes de types purs》，讲 PTS 中的可实现性。**最可能相关。**
   https://theses.hal.science/tel-00770669
2. **Grégoire–Sacchini 2010**，CIC^ 的强正规化，"紧跟 M–W 的证明"。他们可能也碰到并修过同样的问题。
   https://hal.science/hal-00537104
3. Roux 2011 博士论文（基于大小的终止性）：https://hal.univ-lorraine.fr/tel-01746182
4. Miquel 的 λZ（https://hal.science/hal-00150886）以及 2007 年的论文（https://hal.science/hal-00150889）
5. Felicissimo 2024 博士论文（https://theses.hal.science/tel-04751633）、Grienenberger 2025 博士论文（https://theses.hal.science/tel-05142751）。相关性较低。

**付费墙后面的**：需要通过学校图书馆，或者直接写信问作者。

- **Miquel–Werner 2002**《The Not So Simple Proof-Irrelevant Model of CC》，TYPES 2002。Werner 本人后来回头处理了模型的细节。**重要。**
- Sørensen–Urzyczyn 2006，《Lectures on the Curry–Howard Isomorphism》第 14 章"纯类型系统和 λ-立方"。
- Barendregt–Geuvers 2001，《Handbook of Automated Reasoning》中的一章。
- Roux–van Doorn 2014《The Structural Theory of Pure Type Systems》。
- Sacchini 2011 博士论文、Sacchini 2013（LICS）、Barthe 1999《Expanding the Cube》、Miquel 2003（CSL）。

**还要做的**：
- 在 Google Scholar 上打开 M–W 的"被引用"列表，和上面这份对照，补上漏掉的。
- 在 Rocq Zulip 或 TYPES 邮件列表上直接问专家。

# 第二轮（2026-11-28）：TheoremSearch + 网页检索

## 目的

为剩下的两项找先例：完整 ECC 的形式化，以及不需要类型唯一性的提升。

## 结论

1. **不用不可达基数的完整 ECC 强正规化，没有找到形式化先例。** 已有的工作都假定了宇宙（不可达基数）：
   - **Barras 2010《Sets in Coq, Coq in Sets》（JFR）及 2012 年 habilitation，第 5–6 章。**
     - 在 Coq 里用 IZF 加 Grothendieck 宇宙构造 ECC 的一致性模型和强正规化模型。ECC 的那部分是在 Tarski–Grothendieck 集合论中给出的，即假定无穷多个不可达基数。
     - 他本人说明，这么强的公理并非必要："Luo 的 ECC 强正规化证明在 ZF 中即可表达"。
     - 他对 kind 的处理是"一致非空"（`kind_ok`：所有指称都含同一个元素），思路与我们的 (N-pt) 相近。
   - **Grégoire–Sacchini 2010（LPAR，CIC^−，即 CC 加宇宙加带大小的 nat）。**
     - Λ-集的定义里**显式带原子元素 ⊥**，并令 ⊥_{Π(X,Y)} = α ↦ ⊥_{Y_α}。这与我们的规范点是同一个想法。
     - 他们的乘积取全函数空间，没有 𝔈-关系；宇宙用"一列递增的不可达基数"解释。所以在他们的设定下，M–W 的乘积漏洞根本不出现。
     - 原文评论："M–W 避开了不可达基数，但加上归纳类型后恐怕做不到。"他们没有指出 M–W 证明中的问题。
   - → 我们的 ModelECCw.v 同时满足三点：只用一个 Rocq 宇宙、𝔈-关系非平凡、乘积非空（用规范点证明）。这正是 M–W 想要、但证明里有漏洞的那种情形。
2. **"提升不需要类型唯一性"也没有找到先例。** 用 TheoremSearch 查相近的陈述，得到的都限定在函数式 PTS：
   - Felicissimo 2022（EPTS 与 PTS 的等价，λ 和 @ 都带完整标签）；
   - Assaf 2015（函数式 PTS 的类型唯一性）；
   - Roux–van Doorn 2014（RTA-TLCA）：沿用 M–W 式的标注，并针对非函数式 PTS 细化了类型唯一性（sort 之间的关系 ∼κ），讨论的是 WN。
   - Siles–Herbelin 2012 对所有 PTS 证明了 PTS 与 PTS_e 等价，但他们的注解系统不同：λ 不带余域标签，β 只要求标签可转换。我们在 M–W 的紧约化系统里得到的"对类型的引理 15"，没有在文献中找到。
3. **Lasson 2012 博士论文：相关性低。** 只看到研讨会摘要，主题是 PTS 中的可实现性与参数性（从程序语言生成逻辑），不涉及 PTS 的强正规化。

## 用到的来源

- Barras：http://www.lix.polytechnique.fr/~barras/talks/model-cic-2011.pdf ；habilitation：https://gallais.github.io/pdf/barras-habilitation.pdf
- Grégoire–Sacchini 2010：https://hal.science/hal-00537104/document （检索引擎缓存了全文）
- Roux–van Doorn 2014：https://florisvandoorn.com/papers/struct_pts.pdf
- Siles–Herbelin 2012：https://doi.org/10.1017/S0956796812000044
