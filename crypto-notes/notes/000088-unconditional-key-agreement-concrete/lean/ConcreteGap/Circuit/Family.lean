import ConcreteGap.Circuit.Cost
import ConcreteGap.Protocol.Sampling

/-!
# Families of parameters

In a family, the stages and the code are fixed, and the numbers and the fields may grow with the size.
-/

noncomputable section
namespace ConcreteGap
open Complexity Circuit Layout Parameters
open Finset hiding ext

/-- Parameters `p n` for each size `n`, which have the shape `S` and are computed in polynomial time. -/
structure Family where
  p : ℕ → Parameters
  S : Parameters
  K_eq : ∀ n, (p n).K = S.K
  word_eq : ∀ n, (p n).word = S.word
  label_eq : ∀ n, (p n).label = S.label
  code_eq : ∀ n, (p n).code = S.code
  θ_eq : ∀ n j, ((p n).stage j).θ = (S.stage j).θ
  κ_eq : ∀ n j, ((p n).stage j).κ = (S.stage j).κ
  /-- Masks that are more than pairwise independent use a fixed field. -/
  fixed_masks : ∀ j, (S.stage j).θ ≠ 2 → ∀ n, (p n).a = S.a ∧ ((p n).stage j).maskField = (S.stage j).maskField
  numbers : PTime enc fun n => ((p n).a, 2 ^ (p n).a, (p n).columns, (p n).lam, (p n).W)
  μ : ∀ j, PTime enc fun n => ((p n).stage j).μ
  maskField : ∀ j, PrintedModulus enc fun n => ((p n).stage j).maskField
  hash : ∀ j, PrintedHash enc fun n => ((p n).stage j).hash
  valid : ∀ n, (p n).Valid
  wired : S.Wired
  rows_fit : ∀ n, S.code.r ≤ (p n).a ∧ 0 < (p n).lam
  masks_fit : ∀ n, ∀ j < S.K, (p n).MasksFit j
  hash_fits : ∀ n, ∀ j < S.K, (p n).HashFits j

namespace Family
variable (F : Family)

/-- A bit may be shown if it is a fixed bit of the transcript. -/
abbrev runs : Runs where
  Run n := (F.p n).Run
  some _ := ⟨0, _, isConversationOf_conversation _⟩
  coin ω := ω.coin
  MayShow f := ∃ g, IsProj g ∧ ∀ ω, f ω = g ω.transcript

/-- A run from the side of one party. -/
protected abbrev Side : Type := Side F.runs

/-- What the printer sees of it. -/
abbrev code : F.Side → Tree := Side.code

theorem depth_eq (n j : ℕ) : (F.p n).depth j = F.S.depth j := by simp only [Layout.depth, F.word_eq]

theorem classes_eq (n : ℕ) : (F.p n).classes = F.S.classes := by simp only [classes, F.word_eq, F.K_eq]

theorem forks_eq (n : ℕ) : (F.p n).forks = F.S.forks := by simp only [forks, F.word_eq, F.K_eq, F.depth_eq]

theorem buckets_eq (n j : ℕ) : (F.p n).buckets j = (F.p n).columns / 2 ^ (F.S.word j).length := by
  simp only [buckets, Layout.depth, F.word_eq]

theorem lt_K {j : ℕ} (hj : j < F.S.K) (n : ℕ) : j < (F.p n).K := F.K_eq n ▸ hj

theorem word_mem {j : ℕ} (hj : j < F.S.K) : F.S.word j ∈ leaves F.S.forks (F.S.depth 0) [] :=
  List.mem_toFinset.1 (F.wired.1 ▸ mem_image_of_mem _ (mem_range.2 hj))

/-! The printer knows all sizes. -/

theorem ptime_samplerLength (j : ℕ) : PTime enc fun n => (F.p n).samplerLength j := by
  have : PTime enc fun n => (F.p n).a := F.numbers.fst
  have := (F.maskField j).degree
  simp only [samplerLength, talkLength, F.K_eq, F.label_eq, F.depth_eq, F.θ_eq]; ptime

theorem ptime_hashLength (j : ℕ) : PTime enc fun n => (F.p n).hashLength j := by
  have := (F.hash j).F.degree
  have := (F.hash j).V.degree
  simp only [hashLength, Hash.seedLength, F.K_eq]; ptime

theorem known {β : Type} [Coded β] {f : ℕ → β} (h : PTime enc f) : PTime F.code fun a => f a.n := h.pull _ Side.ptime_n

theorem known_a : PTime F.code fun a => (F.p a.n).a := F.known F.numbers.fst
theorem known_tiles : PTime F.code fun a => 2 ^ (F.p a.n).a := F.known F.numbers.snd.fst
theorem known_columns : PTime F.code fun a => (F.p a.n).columns := F.known F.numbers.snd.snd.fst
theorem known_lam : PTime F.code fun a => (F.p a.n).lam := F.known F.numbers.snd.snd.snd.fst
theorem known_W : PTime F.code fun a => (F.p a.n).W := F.known F.numbers.snd.snd.snd.snd

theorem known_buckets (j : ℕ) : PTime F.code fun a => (F.p a.n).buckets j := by
  have := F.known_columns
  simp only [F.buckets_eq]; ptime

theorem known_talkLength (j : ℕ) : PTime F.code fun a => (F.p a.n).talkLength j := by
  have := F.known_a
  simp only [talkLength, F.label_eq, F.depth_eq]; ptime

theorem known_modulus {P : ℕ → Modulus} (h : PrintedModulus enc P) : PrintedModulus F.code fun a => P a.n :=
  ⟨F.known h.degree, F.known h.lower⟩

theorem known_hash (j : ℕ) : PrintedHash F.code fun a => ((F.p a.n).stage j).hash :=
  ⟨F.known_modulus (F.hash j).F, F.known_modulus (F.hash j).V, F.known (F.hash j).f, F.known (F.hash j).η, F.known (F.hash j).C⟩

theorem known_layout : PrintedLayout F.code (fun a => (F.p a.n).toLayout) F.S.toLayout :=
  ⟨fun _ => F.word_eq _, fun _ => F.label_eq _, F.known_a⟩

variable {ι ι' : Type} [Coded ι] [Coded ι']

/-- Each party has its own coins. -/
abbrev HasCoins (Γ : Scope F.Side ι) : Prop := Makes F.code Γ free (fun a (c : Name) => c.1 = a.party) fun a => a.run.coin

/-- Bob has drawn his orders for the classes `Y`. -/
abbrev HasOrders (Γ : Scope F.Side ι) (s : F.Side → ℕ) (Y : Finset (List F2)) : Prop :=
  Makes F.code Γ s (fun a (k : List F2 × ℕ × ℕ × ℕ) => a.party = bob ∧ k.1 ∈ Y ∧
      k.2.1 < (F.p a.n).columns / 2 ^ k.1.length ∧ k.2.2.1 < (F.p a.n).a ∧ k.2.2.2 < (F.p a.n).a + (F.p a.n).a)
    fun a k => orderRow (drawOrder ((F.p a.n).orderCoins a.run.coin k.1 k.2.1)) k.2.2.1 k.2.2.2

/-- What both parties hold at the start of stage `j`. -/
structure Ready (Γ : Scope F.Side ι) (j : ℕ) : Prop where
  coins : F.HasCoins Γ
  orders : F.HasOrders Γ free F.S.classes
  sheets : ∀ k < F.S.K, Cube F.code Γ free (fun a => (F.p a.n).buckets k) (fun a => 2 ^ (F.p a.n).a)
    (fun a => (F.p a.n).lam + F.S.depth k) fun a => a.run.sheet a.party ((F.p a.n).word k)
  past : ∀ k < j, Mat F.code Γ free (fun a => (F.p a.n).buckets k) (fun a => (F.p a.n).talkLength k) fun a => a.run.talk k
  sampler : Vec F.code Γ free (fun a => (F.p a.n).samplerLength j) fun a => pad (a.run.seed j).1
  hashSeed : Vec F.code Γ free (fun a => (F.p a.n).hashLength j) fun a => pad (a.run.seed j).2.1
  offset : Vec F.code Γ free (fun a => (F.p a.n).samplerLength (j + 1)) fun a => pad (a.run.seed j).2.2

variable {F} in
theorem Ready.within {Γ : Scope F.Side ι} {Γ' : Scope F.Side ι'} {j : ℕ} (h : F.Ready Γ j)
    (_ : Within F.code Γ' F.code Γ fun a => a) : F.Ready Γ' j :=
  ⟨h.coins.within, h.orders.within, fun k hk => (h.sheets k hk).within, fun k hk => (h.past k hk).within, h.sampler.within,
    h.hashSeed.within, h.offset.within⟩

end Family
end ConcreteGap
