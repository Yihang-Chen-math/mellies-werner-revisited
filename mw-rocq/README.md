# Rocq 形式化：修补后的 Melliès–Werner 通用强正规化定理

在 Rocq 9.3.0 下测试，约 5900 行，**没有 `Admitted`，也没有自定义公理**。

构建需要 Rocq 9.x 和它的标准库（例如 `opam install rocq-prover`）：

    make               # 约 5 秒
    make assumptions   # 打印主要定理用到的公理（Assumptions.v）
    ./build.sh         # 从零逐个编译，最后打印公理

## 最终结果（Final.v）

| 定理 | 系统 |
|---|---|
| `F_SN_unlabeled` | 普通 System F |
| `CC_SN_unlabeled` | 普通构造演算 |
| `ECC_SN_unlabeled` | 普通 ECC_3：sort 为 *、□₁、□₂、□₃，规则为 (s,*,*)、(*,□ₖ,□ₖ)、(□ⱼ,□ₖ,□_max(j,k)) |
| `ECCw_SN_unlabeled` | **普通完整 ECC**：sort 为 *、□₁、□₂、…（所有层），规则同上 |
| `s4_SN_unlabeled` | 反例 PTS s4。它不是函数式的，原文的假设（类型唯一性）在其中不成立 |

每条的结论都是：若 Γ ⊢ t : T，则 t 与 T 在 β 下强正规化。

"普通"指 Barendregt 式的 PTS：项没有标签，转换规则用 β-可转换 =β（见 Lift.v 的 `utyp`）。

推导链如下：
1. 通用定理 `typed_SN`：任意满足模型条件的 PTS，其带标签项在紧约化下 SN。
2. 四个模型满足这些条件：`F_SN`、`CC_SN`、`ECC_SN`、`ECCw_SN`。对 s4，用 PTS 态射 s4 → 完整 ECC 得到 `s4_SN`（Morph.v）。
3. 第 7 节的提升 `unlabeled_SN`：对**任意** PTS 成立，只要带标签系统紧 SN，**不需要类型唯一性**。

防空真检查：
- `polyIdU_typed`/`polyIdU_SN`：普通 F 中的多态恒等函数。
- `redexU_typed`/`redexU_steps`/`redexU_SN`：普通 CC 中一个可类型化、会约化的类型层面 β-约化式。
- `uRedex1`、`uRedex2`：普通 ECC_3 中的 (ΛA:□₁. λx:A. x) * 和 (ΛK:□₂. λx:K. x) □₁。它们用到了对宇宙的量化。
- `k4_two_types`/`k4_SN`：s4 中同一个无标签项 λx:*.* 有两个不可转换的类型，它仍被结论覆盖。
- `wRedex_typed`/`wRedex_steps`/`wRedex_SN`：对**每个** n，普通 ECC 中的 (ΛK:□ₙ₊₂. λx:K. x) □ₙ₊₁。

## 文件与主要定理

| 文件 | 内容 | 主要结果 |
|---|---|---|
| Syntax.v | de Bruijn 项、带标签的紧 β 约化、SN、类型系统 ⊢⁺ | 替换代数；`step_subst`；`SN_Pi` |
| Meta.v | 重命名、替换、类型正确性；原始系统 `typ0`（与原文 p.3–4 一致） | `typ0_typ : typ0 ⊆ typ` |
| Generic.v | CR 候选、Λ-集、模型的 20 条假设、解释、Pres、可靠性、自实现 | `typed_SN`；`typed0_SN` |
| ModelF.v | System F 模型（𝔈 = ∅） | `F_SN`、`F_SN0` |
| ModelCC.v | CC 模型（𝔈 = unit，≅_□ 取"骨架相同"，不是全关系） | `CC_SN`、`CC_SN0`；`redexK_SN` |
| ModelECC.v | ECC_3 模型：每层一个 Rocq 宇宙，𝔈 = ∅；值带层标签；层代码取 ε 选出的规范代码；逐层的乘积是宇宙多态的 `pcode@{u}` | `ECC_SN`、`ECC_SN0`；`kRedex_SN` |
| ModelECCw.v | **完整 ECC 模型，只用一个 Rocq 宇宙**：<br>• 骨架只记录本层结构，低层依赖擦除到通用类型 `Ul`<br>• 𝔈 = ℕ：本层上 ≅ 取"骨架相同"，≡ 是按骨架递归的异构逻辑关系 `rel`<br>• 函数值自带定义域谓词，(3.2) 逐字成立<br>• 规范点 `CPt` 证明 (N-pt)，不需要唯一可读性<br>• 逐层生成 `GenAt`/`GSUpTo`，主不变量 `GS_good` | `ECCw_SN`、`ECCw_SN0`；`cp_rel`、`cp_car`、`GS_good` |
| Sanity.v | 防空真检查（带标签） | `polyId_SN` |
| Loose.v | 原文第 7 节前半，**对任意 PTS 成立**：<br>• 松约化合流（引理 13）<br>• 紧约化的主体归约（引理 5）<br>• 良类型的紧正规形是松正规形（定理 3 的核心）<br>• 模拟：一步松约化可以用至少一步紧约化模拟 | `lred_confluent`、`subject_reduction`、`typed_tnf_lnf`、`simulation`、`typed_LSN` |
| Lift.v | 原文第 7 节后半：<br>• 无标签项、擦除 er、普通 PTS 的类型系统<br>• 无标签合流性（由松合流转移得到）<br>• 原文形式的引理 15（需要类型唯一性）及其反例<br>• **对类型的引理 15**（任意 PTS）<br>• 定理 4、推论 2（任意 PTS） | `lemma15`、`lemma15_fails`、`uniq_fails`、`er_inj_ty`、`lemma15_ty`、`lift_typ`、`unlabeled_SN`、`functional_uniq` |
| Morph.v | PTS 态射：保持 sort 公理和规则的 sort 映射保持带标签类型判断，并反射 SN | `smap_typ`、`SN_morph` |
| Final.v | 组装成普通 F、CC、ECC_3、完整 ECC、s4 的强正规化 | 见上 |
| Assumptions.v | 打印主要定理依赖的公理 | — |

## 第 7 节：为什么不需要类型唯一性

- 原文的引理 15 对任意良类型项陈述，需要 p.27 的 *Assumption*。没有这条假设时，它在 s4 中不成立（`lemma15_fails`）：
  - λ_{x:*.□₁}* 和 λ_{x:*.□₂}* 都可类型化，擦除相同，但不可转换。
- 定理 4 只在**类型**上用到引理 15，而对类型的版本 `lemma15_ty` 在任意 PTS 中成立（`er_inj_ty`）。原因有两个：
  - λ 永远不是类型。它在类型里只出现在期望类型确定的位置上，余域标签由 Π-单射找回。
  - 中性项（变量或应用开头）在任意 PTS 中类型唯一，应用的标签由此确定。
- 上面的反例不是类型：λ 的类型在顶层不受约束。
- `lemma15`（原文形式）和 `functional_uniq`（函数式 PTS 满足类型唯一性）仍保留在 Lift.v 中，作为与原文的对照，最终结果不依赖它们。

## 依赖的公理（`Print Assumptions`）

- `typed_LSN`：`functional_extensionality_dep`、`classic`。
- 通用定理：再加 `constructive_definite_description`。
- 模型：再加 `constructive_indefinite_description`（ε 选择）。CC 和 ECC_3 模型再加 `propositional_extensionality`。
- `CC_SN_unlabeled`、`ECC_SN_unlabeled` 依赖以上全部五条；`F_SN_unlabeled`、`ECCw_SN_unlabeled`、`s4_SN_unlabeled` 依赖除命题外延性以外的四条。
- ECC_3 模型用到的证明无关性（UIP）是由 `classic` 推出的标准库引理，不是新公理。

这些都是 Rocq 标准库里互相相容的经典公理。

## 与纸面证明（../mw-proof）的对应和差异

- 解释是一个 `Fixpoint I`，同时返回类型解释和项解释两个 option。它依赖经典判定，所以不可计算，但这对证明没有影响。
- 为了让 Π 的 X₀ 之外取规范值，`Yof`/`Fof` 用到了判定。这样 Pres 只需要在 X₀ 上逐点相等。
- "剥离 TTPi 子推导"在 Rocq 里用动机中的 `PiInfo` 分量实现，因为 Rocq 无法引用证明项的子推导。原文 p.15、p.17 也用了这一步。
- CC 模型与原文不同：原文按"层"划分，这里按依赖擦除后的"骨架"划分，因此 ≅_□ 是"骨架相同"。
  这个选择让载体类型满足严格正性。它与原文的层模型一样满足所有条件，但并不是原文的那个模型。
- 完整 ECC 模型（ModelECCw.v）与原文一样不需要不可达基数，也用非平凡的 𝔈-关系；但它按骨架而不是按层号分层，并把低层的依赖擦除到通用类型里。详见 ../mw-proof/07-cc-model.md §7.5。
- ECC_3 模型（ModelECC.v）走的是另一条路：用 Rocq 宇宙代替不可达基数，𝔈 取空集。它只覆盖有限多层，保留作对照。
  - 层 i 的类型就是 Type@{u_i} 中的类型，乘积就是 Rocq 的依赖函数类型。
  - 实现上有一个要点：在宇宙多态的引理中，比较不同宇宙实例的同一常量时，Rocq 会自行加上 u = v 的约束。所以类型之间从不直接比较，值只通过 ε 从存在性证明中取出，层代码取规范代码。
- 第 7 节：原文推论 2 没有给出证明。这里补上了所需的模拟引理（`simulation`）：
  先用推论 1 把约化式两边的标签正规化到同一个正规形，再做一步紧 β。

## 未形式化的部分

- 原文 ECC 模型的字面版本（按"层号"分层的集合论构造）。我们形式化的是同一思路下的模型 ModelECCw.v；原文模型本身的纸面分析见 ../mw-proof/07-cc-model.md §7.3。
