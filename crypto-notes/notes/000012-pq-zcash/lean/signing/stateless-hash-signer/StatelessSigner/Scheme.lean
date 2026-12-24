import HashSignerSecurity.Base
/-! The scheme, generic in widths, heights and chain parameters. -/
open Finset BigOperators
namespace HashSigs
/-- Addresses. node l 0 is the second leaf call (type 2), fnode I i 0 a FORS leaf (type 5).
At type 4 the counter word is written into the address. -/
inductive Addr (Γ : Type)
  | chain (l α i p : ℕ) | leaf0 (l α : ℕ) | node (l j β : ℕ) | dg (l α : ℕ) (γ : Γ)
  | fnode (I i j β : ℕ) | fkey (I : ℕ)
inductive Sec
  | start (l α i : ℕ) | fors (I i J : ℕ)

/-- L layers of heights hs, k FORS trees of height a, v chains with positions 0..w, digit sum d;
the first leaf call takes sp ends. -/
structure Par (Γ Val Out Y : Type) where
  (L a k v w d sp : ℕ)
  hs : ℕ → ℕ
  tr : Out → Val
  dig : Out → Y
  digit : Y → ℕ → ℕ
  win : Y → Bool
  search : List Γ
  idx : Out → ℕ
  lf : Out → ℕ → ℕ
  L_pos : 0 < L
  d_pos : 0 < d
  digit_le : ∀ y i, digit y i ≤ w
  digit_inj : ∀ y y', (∀ i < v, digit y i = digit y' i) → y = y'
  win_sum : ∀ y, win y = true → ∑ i ∈ range v, digit y i = d
  idx_lt : ∀ D, idx D < 2 ^ (∑ l ∈ range L, hs l)
  lf_lt : ∀ D i, lf D i < 2 ^ a

/-- The values that Vf reads, besides P and R, by position. -/
structure Raw (Γ Val : Type) where
  fs : ℕ → Val
  fp : ℕ → ℕ → Val
  ctr : ℕ → Γ
  xs : ℕ → ℕ → Val
  path : ℕ → ℕ → Val

namespace Par
variable {Γ Val Out Y : Type} (π : Par Γ Val Out Y)
def cum (l : ℕ) : ℕ := ∑ i ∈ range l, π.hs i
def inD (y : Y) : Prop := ∑ i ∈ range π.v, π.digit y i = π.d
/-- The cell of x_p. -/
def xc (l α i p : ℕ) : Addr Γ ⊕ Sec := if p < π.w then .inl (.chain l α i p) else .inr (.start l α i)
/-- Root of tree α of layer l; below the last layer, the FORS key. -/
def root (l α : ℕ) : Addr Γ := if l < π.L then .node l (π.hs l) α else .fkey α
def ends (l α : ℕ) : List (Addr Γ ⊕ Sec) := (List.range π.v).map fun i => π.xc l α i 0
def kids : Addr Γ → List (Addr Γ ⊕ Sec)
  | .chain l α i p => [π.xc l α i (p + 1)]
  | .leaf0 l α => (π.ends l α).take π.sp
  | .node l 0 α => .inl (.leaf0 l α) :: (π.ends l α).drop π.sp
  | .node l (j + 1) β => [.inl (.node l j (2 * β)), .inl (.node l j (2 * β + 1))]
  | .dg l α _ => [.inl (π.root (l + 1) α)]
  | .fnode I i 0 J => [.inr (.fors I i J)]
  | .fnode I i (j + 1) β => [.inl (.fnode I i j (2 * β)), .inl (.fnode I i j (2 * β + 1))]
  | .fkey I => (List.range π.k).map fun i => .inl (.fnode I i π.a 0)
def rank : Addr Γ → ℕ
  | .chain _ _ _ p => π.w - p
  | .leaf0 .. => π.w + 1
  | .node _ j _ => π.w + 2 + j
  | .dg l _ _ => π.w + 3 + π.hs (l + 1) + π.a
  | .fnode _ _ j _ => j
  | .fkey _ => π.a + 1
theorem mem_ends {l α c} (h : c ∈ π.ends l α) : ∃ i < π.v, c = π.xc l α i 0 := by
  simp only [ends, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h; exact ⟨i, hi, rfl⟩
theorem xc_inl {l α i p T} (h : Sum.inl T = π.xc l α i p) : p < π.w ∧ T = .chain l α i p := by
  unfold xc at h; split_ifs at h; exact ⟨‹_›, by injection h⟩
def graph : Graph (Addr Γ) Sec Val Out where
  tr := π.tr
  kids := π.kids
  rank := π.rank
  rank_lt := by
    intro T T' h
    rcases T with ⟨l, α, i, p⟩ | ⟨l, α⟩ | ⟨l, _ | j, β⟩ | ⟨l, α, γ⟩ | ⟨I, i, _ | j, β⟩ | I
    · obtain ⟨h1, rfl⟩ := π.xc_inl (List.mem_singleton.1 h); simp only [rank]; omega
    · obtain ⟨i, _, h⟩ := π.mem_ends (List.mem_of_mem_take h)
      obtain ⟨h1, rfl⟩ := π.xc_inl h; simp only [rank]; omega
    · rcases List.mem_cons.1 h with h | h
      · cases h; simp [rank]
      · obtain ⟨i, _, h⟩ := π.mem_ends (List.mem_of_mem_drop h)
        obtain ⟨h1, rfl⟩ := π.xc_inl h; simp only [rank]; omega
    · simp only [kids, List.mem_cons, Sum.inl.injEq, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [rank]
    · simp only [kids, List.mem_cons, Sum.inl.injEq, List.not_mem_nil, or_false] at h
      subst h; unfold root; split_ifs <;> simp only [rank] <;> omega
    · simp [kids] at h
    · simp only [kids, List.mem_cons, Sum.inl.injEq, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [rank]
    · simp only [kids, List.mem_map, Sum.inl.injEq] at h
      obtain ⟨i, _, rfl⟩ := h; simp [rank]
def top : Addr Γ := .node 0 (π.hs 0) 0
/-- Addresses in range. -/
def ok : Addr Γ → Prop
  | .chain l α i p => l < π.L ∧ α < 2 ^ π.cum (l + 1) ∧ i < π.v ∧ p < π.w
  | .leaf0 l α => l < π.L ∧ α < 2 ^ π.cum (l + 1)
  | .node l j β => l < π.L ∧ j ≤ π.hs l ∧ β < 2 ^ (π.cum l + (π.hs l - j))
  | .dg l α _ => l < π.L ∧ α < 2 ^ π.cum (l + 1)
  | .fnode I i j β => I < 2 ^ π.cum π.L ∧ i < π.k ∧ j ≤ π.a ∧ β < 2 ^ (π.a - j)
  | .fkey I => I < 2 ^ π.cum π.L
def okS : Sec → Prop
  | .start l α i => l < π.L ∧ α < 2 ^ π.cum (l + 1) ∧ i < π.v
  | .fors I i J => I < 2 ^ π.cum π.L ∧ i < π.k ∧ J < 2 ^ π.a
/-- γ*: the first counter of the search whose digest is windowed. -/
def gs (V : Addr Γ → Out) (l α : ℕ) : Option Γ :=
  π.search.find? fun γ => π.win (π.dig (V (.dg l α γ)))
/-- The digits a_i of key (l, α); zero if the search fails. -/
def dgt (V : Addr Γ → Out) (l α i : ℕ) : ℕ :=
  match π.gs V l α with
  | none => 0
  | some γ => π.digit (π.dig (V (.dg l α γ))) i
/-- α_l is al I (l+1); al I l is the index of its tree. -/
def al (I l : ℕ) : ℕ := I / 2 ^ (π.cum π.L - π.cum l)
def sib (x : ℕ) : ℕ := if x % 2 = 0 then x + 1 else x - 1

/-- The body of a signature, of fixed size. -/
structure Body where
  fs : Fin π.k → Val
  fp : Fin π.k → Fin π.a → Val
  ctr : Fin π.L → Γ
  xs : Fin π.L → Fin π.v → Val
  path : (l : Fin π.L) → Fin (π.hs l) → Val
variable {π} in
def Body.raw [Inhabited Γ] [Inhabited Val] (b : π.Body) : Raw Γ Val where
  fs i := if h : i < π.k then b.fs ⟨i, h⟩ else default
  fp i j := if h : i < π.k ∧ j < π.a then b.fp ⟨i, h.1⟩ ⟨j, h.2⟩ else default
  ctr l := if h : l < π.L then b.ctr ⟨l, h⟩ else default
  xs l i := if h : l < π.L ∧ i < π.v then b.xs ⟨l, h.1⟩ ⟨i, h.2⟩ else default
  path l j := if h : l < π.L ∧ j < π.hs l then b.path ⟨l, h.1⟩ ⟨j, h.2⟩ else default
/-- The signer, reading a table; it fails if a counter is missing. -/
def signT (V : Addr Γ → Out) (S : Sec → Val) (D : Out) : Option π.Body :=
  if h : ∀ l : Fin π.L, (π.gs V l (π.al (π.idx D) (l + 1))).isSome then some
    { fs := fun i => S (.fors (π.idx D) i (π.lf D i))
      fp := fun i j => π.tr (V (.fnode (π.idx D) i j (sib (π.lf D i / 2 ^ (j : ℕ)))))
      ctr := fun l => (π.gs V l _).get (h l)
      xs := fun l i => π.graph.cell V S
        (π.xc l (π.al (π.idx D) (l + 1)) i (π.dgt V l (π.al (π.idx D) (l + 1)) i))
      path := fun l j => π.tr (V (.node l j (sib (π.al (π.idx D) (l + 1) / 2 ^ (j : ℕ))))) }
  else none

section Vf
variable (h : Addr Γ → List Val → Out) (σ : Raw Γ Val)
abbrev Ev (Γ Val : Type) := List (Addr Γ × List Val)
/-- Walk chain i from position p to 0. -/
def walk (l α i : ℕ) : ℕ → Val → Val
  | 0, z => z
  | p + 1, z => walk l α i p (π.tr (h (.chain l α i p) [z]))
def walkT (l α i : ℕ) : ℕ → Val → Ev Γ Val
  | 0, _ => []
  | p + 1, z => (.chain l α i p, [z]) :: walkT l α i p (π.tr (h (.chain l α i p) [z]))
def pair (x : ℕ) (a b : Val) : List Val := if x % 2 = 0 then [a, b] else [b, a]
def climb (ad : ℕ → ℕ → Addr Γ) (path : ℕ → Val) (x : ℕ) (o : Out) : ℕ → Out
  | 0 => o
  | j + 1 => h (ad (j + 1) (x / 2 ^ (j + 1))) (pair (x / 2 ^ j) (π.tr (climb ad path x o j)) (path j))
def climbT (ad : ℕ → ℕ → Addr Γ) (path : ℕ → Val) (x : ℕ) (o : Out) (n : ℕ) : Ev Γ Val :=
  (List.range n).map fun j =>
    (ad (j + 1) (x / 2 ^ (j + 1)), pair (x / 2 ^ j) (π.tr (π.climb h ad path x o j)) (path j))
def yv (l α : ℕ) (o : Out) : Y := π.dig (h (.dg l α (σ.ctr l)) [π.tr o])
def endsV (l α : ℕ) (o : Out) : List Val :=
  (List.range π.v).map fun i => π.walk h l α i (π.digit (π.yv h σ l α o) i) (σ.xs l i)
def leafM (l α : ℕ) (o : Out) : List Val :=
  π.tr (h (.leaf0 l α) ((π.endsV h σ l α o).take π.sp)) :: (π.endsV h σ l α o).drop π.sp
def layer (l α : ℕ) (o : Out) : Out :=
  π.climb h (.node l) (σ.path l) α (h (.node l 0 α) (π.leafM h σ l α o)) (π.hs l)
def layerT (l α : ℕ) (o : Out) : Ev Γ Val :=
  (.dg l α (σ.ctr l), [π.tr o]) ::
  ((List.range π.v).flatMap fun i => π.walkT h l α i (π.digit (π.yv h σ l α o) i) (σ.xs l i)) ++
  (.leaf0 l α, (π.endsV h σ l α o).take π.sp) :: (.node l 0 α, π.leafM h σ l α o) ::
  π.climbT h (.node l) (σ.path l) α (h (.node l 0 α) (π.leafM h σ l α o)) (π.hs l)
/-- Layers l-1, .., 0 accept, from the output o at the root of tree α of layer l. -/
def up (vk : Out) : ℕ → ℕ → Out → Prop
  | 0, _, o => o = vk
  | l + 1, α, o => π.inD (π.yv h σ l α o) ∧ up vk l (α / 2 ^ π.hs l) (π.layer h σ l α o)
def upT : ℕ → ℕ → Out → Ev Γ Val
  | 0, _, _ => []
  | l + 1, α, o => π.layerT h σ l α o ++ upT l (α / 2 ^ π.hs l) (π.layer h σ l α o)
def fleafO (D : Out) (i : ℕ) : Out := h (.fnode (π.idx D) i 0 (π.lf D i)) [σ.fs i]
def froots (D : Out) : List Val := (List.range π.k).map fun i =>
  π.tr (π.climb h (.fnode (π.idx D) i) (σ.fp i) (π.lf D i) (π.fleafO h σ D i) π.a)
def forsT (D : Out) : Ev Γ Val :=
  ((List.range π.k).flatMap fun i => (.fnode (π.idx D) i 0 (π.lf D i), [σ.fs i]) ::
    π.climbT h (.fnode (π.idx D) i) (σ.fp i) (π.lf D i) (π.fleafO h σ D i) π.a) ++
  [(.fkey (π.idx D), π.froots h σ D)]
/-- Vf after the digest D, with h = H(P', .) for the parameter P' of the signature. -/
def vfD (vk D : Out) : Prop :=
  π.up h σ vk π.L (π.idx D) (h (.fkey (π.idx D)) (π.froots h σ D))
/-- The evaluations of types 1 to 7 that Vf makes, in order. -/
def trace (D : Out) : Ev Γ Val :=
  π.forsT h σ D ++ π.upT h σ π.L (π.idx D) (h (.fkey (π.idx D)) (π.froots h σ D))
end Vf

section Full
variable {P R M : Type} [Inhabited Γ] [Inhabited Val]
  (H : P → Addr Γ → List Val → Out) (H8 : P → R → Out → M → Out)
def vkOf (p : P) (S : Sec → Val) : Out := π.graph.tab (H p) S π.top
/-- Sign, from the parameter, the secrets and the randomiser R(o, m). -/
def sign (p : P) (S : Sec → Val) (r : R) (m : M) : Option (P × R × π.Body) :=
  (π.signT (π.graph.tab (H p) S) S (H8 p r (π.vkOf H p S) m)).map fun b => (p, r, b)
def Vf (vk : Out) (m : M) (σ : P × R × π.Body) : Prop :=
  π.vfD (H σ.1) σ.2.2.raw vk (H8 σ.1 σ.2.1 vk m)
def VfT (vk : Out) (m : M) (σ : P × R × π.Body) : Ev Γ Val :=
  π.trace (H σ.1) σ.2.2.raw (H8 σ.1 σ.2.1 vk m)
end Full

/-- Not public. -/
def hid (V : Addr Γ → Out) : Addr Γ ⊕ Sec → Prop
  | .inl (.chain l α i p) => π.dgt V l α i < p ∧ p < π.w
  | .inr (.start l α i) => π.dgt V l α i < π.w
  | .inr (.fors ..) => True
  | _ => False
/-- The output o gives V_T: n bits, n' bits of the table's digest at type 4, all bits at the top. -/
def hit (V : Addr Γ → Out) : Addr Γ → Out → Prop
  | .dg l α _, o => ∃ γ, π.gs V l α = some γ ∧ π.dig o = π.dig (V (.dg l α γ))
  | T, o => (T = π.top → o = V T) ∧ π.tr o = π.tr (V T)
def sel (D : Out) : Set Sec := {s | ∃ i < π.k, s = .fors (π.idx D) i (π.lf D i)}
end Par
end HashSigs
