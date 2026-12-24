import RedrawFloors.TreeCallStep
/-! Schemes whose honest values sit on a graph of oracle cells: the data and the world of honest values. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
namespace Graph
open Tree (U U_inj U_ext unif_eq Balanced cov cov_nonneg cov_one cov_step cov_avg ovl ovl_nonneg ovl_step
  over_upd cast_T)

/-- Each position p has one honest cell, a function of the seed z and of the honest answers a at
positions of lower rank.  kid p is the input that may be secret (none: the seed).  Kn lists the
positions whose answers the forger is given once the messages ms are signed. -/
structure Frame (P X V Y M I K B SK PK S : Type) [Fintype Y] [Nonempty Y] where
  sc : Scheme X Y M Y Unit SK PK S
  rV : Y → V
  rI : Y → I
  rD : Y → K → B
  pos : X → P
  cell : Y → (P → Y) → P → X
  rank : P → ℕ
  kid : P → Option P
  kv : X → V
  ixp : M → P
  dmp : M → P
  dg : X → Option (I × M)
  Kn : (P → Y) → List M → P → Prop
  once : Prop
  G0 : P → Prop
  SG : I → M → P → Prop
  skH : Y → SK
  pkH : (P → Y) → PK
  sigH : (P → Y) → M → S
  mu : ∀ x, sc.μ x = Law.unif Y
  coin0 : sc.coin0 = Law.unif Y
  pos_cell : ∀ z a p, pos (cell z a p) = p
  cell_rank : ∀ z a b p, (∀ q, rank q < rank p → b q = a q) → cell z b p = cell z a p
  kv_cell : ∀ z a ms p, (¬ ∃ q, kid p = some q ∧ Kn a ms q) → kv (cell z a p) = rV ((kid p).elim z a)
  kn_sm : ∀ a b ms, (∀ p, Kn a ms p → b p = a p) → ∀ p, Kn b ms p ↔ Kn a ms p
  kn_mono : ∀ a ms m p, Kn a ms p → Kn a (m :: ms) p
  opn : ∀ a ms p q, kid p = some q → Kn a ms q → Kn a ms p ∧
    ∀ z z' b, (∀ p, Kn a ms p → b p = a p) → cell z' b p = cell z a p
  ix_kn : ∀ a ms m, Kn a ms (ixp m) ↔ m ∈ ms
  dm_kn : ∀ a ms m, Kn a ms (dmp m) ↔ m ∈ ms
  ix_dm : ∀ m m', ixp m ≠ dmp m'
  dg_some : ∀ x i m, dg x = some (i, m) → pos x = dmp m
  dg_none : ∀ x m, dg x = none → pos x ≠ dmp m
  cell_dm : ∀ z a m y p, cell z (Function.update a (dmp m) y) p = cell z a p
  gen_run : ∀ z a f, (∀ p, f (cell z a p) = a p) → (sc.Gen z).run f = (skH z, pkH a)
  gen_calls : ∀ z a f, (∀ p, f (cell z a p) = a p) →
    ∀ x, x ∈ (sc.Gen z).calls f ↔ x = cell z a (pos x) ∧ G0 (pos x)
  sign_run : ∀ z a f m r, (∀ p, f (cell z a p) = a p) → (sc.Sign (skH z) m r).run f = sigH a m
  sign_calls : ∀ z a f m r, (∀ p, f (cell z a p) = a p) →
    ∀ x, x ∈ (sc.Sign (skH z) m r).calls f ↔ x = cell z a (pos x) ∧ SG (rI (a (ixp m))) m (pos x)
  pk_sm : ∀ a b ms, (∀ p, Kn a ms p → b p = a p) → pkH b = pkH a
  sig_sm : ∀ a b ms m, m ∈ ms → (∀ p, Kn a ms p → b p = a p) → sigH b m = sigH a m
  forgery : ∀ z a ms m s f, m ∉ ms →
    (once → ∀ m1 ∈ ms, ∀ m2 ∈ ms, rI (a (ixp m1)) = rI (a (ixp m2)) → m1 = m2) → (sc.Ver (pkH a) m s).run f = true →
    (∀ x ∈ (sc.Ver (pkH a) m s).calls f, (x = cell z a (pos x) → ∃ q, kid (pos x) = some q ∧ Kn a ms q) ∧
      (dg x = none → rV (f x) = rV (a (pos x)) → x = cell z a (pos x))) →
    ∃ x ∈ (sc.Ver (pkH a) m s).calls f, ∃ i, dg x = some (i, m) ∧
      ∀ g, ∃ m' ∈ ms, rI (a (ixp m')) = i ∧ rD (a (dmp m')) g = rD (f x) g

inductive Ix (P X : Type)
  | z
  | h (p : P)
  | g (x : X)

variable {P X V Y M I K B SK PK S : Type} [Fintype P] [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y]
  [Fintype M] [Fintype I] [Fintype K] [Fintype B]
instance : Fintype (Ix P X) := derive_fintype% _

abbrev Wd (P X Y : Type) := Ix P X → Y
def hv (ω : Wd P X Y) : P → Y := fun p => ω (.h p)

section upd
omit [Fintype P] [Fintype X] [Fintype Y] [Nonempty Y]
@[simp] lemma hv_g (ω : Wd P X Y) (x y) : hv (Function.update ω (.g x) y) = hv ω := by
  funext p; simp [hv]
@[simp] lemma hv_h (ω : Wd P X Y) (p y) :
    hv (Function.update ω (.h p) y) = Function.update (hv ω) p y := by
  funext q
  by_cases h : q = p
  · subst h; simp [hv]
  · simp [hv, h]
end upd

namespace Frame
variable (F : Frame P X V Y M I K B SK PK S) (r : ℕ)

def Hon (z : Y) (a : P → Y) (x : X) : Prop := x = F.cell z a (F.pos x)
def src (ω : Wd P X Y) (x : X) : Ix P X := if F.Hon (ω .z) (hv ω) x then .h (F.pos x) else .g x
def prog (ω : Wd P X Y) (x : X) : Y := ω (F.src ω x)
def sw (ω : Wd P X Y) : Ix P X → Ix P X
  | .z => .z
  | .h p => .g (F.cell (ω .z) (hv ω) p)
  | .g x => F.src ω x
def Opn (a : P → Y) (ms : List M) (p : P) : Prop := ∃ q, F.kid p = some q ∧ F.Kn a ms q
def bad (ω : Wd P X Y) (ms : List M) (x : X) : Prop :=
  F.Hon (ω .z) (hv ω) x ∧ ¬ F.Opn (hv ω) ms (F.pos x)
def Good (ω : Wd P X Y) (ms : List M) (x : X) : Prop :=
  F.Hon (ω .z) (hv ω) x ∧ F.Opn (hv ω) ms (F.pos x)
def idl (ω : Wd P X Y) (ms : List M) (x : X) : Y := if F.bad ω ms x then ω (.g x) else F.prog ω x
def Known (ω : Wd P X Y) (ms : List M) (sn : Finset X) : Ix P X → Prop
  | .z => False
  | .h p => F.Kn (hv ω) ms p
  | .g x => x ∈ sn
def Sm (ms : List M) (sn : Finset X) (ω ω' : Wd P X Y) : Prop := ∀ i, F.Known ω ms sn i → ω' i = ω i
def Dl (a : P → Y) (i : I) : List M → List Y
  | [] => []
  | m :: ms => if m ∉ ms ∧ F.rI (a (F.ixp m)) = i then a (F.dmp m) :: Dl a i ms else Dl a i ms
def psi (z : Y) (a : P → Y) (ms : List M) (x : X) (y : Y) : ℝ :=
  match F.dg x with
  | none => ind (F.rV y = F.rV (a (F.pos x)) ∧ ¬ F.Hon z a x)
  | some (i, m) => if m ∈ ms then 0 else cov F.rD r (F.rD y) (F.Dl a i ms)
def Ov (a : P → Y) (ms : List M) (N : ℕ) : ℝ := ∑ i, ovl r (1 / Fintype.card I) N (F.Dl a i ms).length
def HR (ω : Wd P X Y) (ms : List M) (x : X) : Prop :=
  F.Hon (ω .z) (hv ω) x ∧ (F.G0 (F.pos x) ∨ ∃ m ∈ ms, F.SG (F.rI (hv ω (F.ixp m))) m (F.pos x))

section nofin
omit [Fintype P] [Fintype X] [Fintype V] [Fintype M] [Fintype I] [Fintype K] [Fintype B]
lemma hon_cell (z a p) : F.Hon z a (F.cell z a p) := by rw [Hon, F.pos_cell]
lemma prog_cell (ω : Wd P X Y) (p) : F.prog ω (F.cell (ω .z) (hv ω) p) = hv ω p := by
  rw [prog, src, if_pos (F.hon_cell ..), F.pos_cell]; rfl
lemma sw_sw (ω : Wd P X Y) (i) : F.sw ω (F.sw ω i) = i := by
  cases i with
  | z => rfl
  | h p => simp only [sw, src, if_pos (F.hon_cell ..), F.pos_cell]
  | g x =>
    simp only [sw, src]
    split_ifs with h
    · simp only [sw]; exact congrArg _ h.symm
    · simp only [sw, src, if_neg h]
lemma sw_inj : Function.Injective fun (ω : Wd P X Y) i => ω (F.sw ω i) := by
  intro a b h
  have h' : ∀ i, a (F.sw a i) = b (F.sw b i) := congrFun h
  have hz : a .z = b .z := h' .z
  have h1 : ∀ n p, F.rank p < n → hv a p = hv b p := by
    intro n
    induction n with
    | zero => intro p h; omega
    | succ n ih =>
      intro p hp
      have e : F.cell (a .z) (hv a) p = F.cell (b .z) (hv b) p := by
        rw [hz]; exact F.cell_rank _ _ _ _ fun q hq => ih q (by omega)
      have := h' (.g (F.cell (a .z) (hv a) p))
      change F.prog a _ = F.prog b _ at this
      rwa [prog_cell, e, prog_cell] at this
  have h2 : hv a = hv b := funext fun p => h1 _ p (Nat.lt_succ_self _)
  have hs : F.sw a = F.sw b := by
    funext i
    cases i <;> simp only [sw, src, hz, h2]
  funext i
  have := h' (F.sw a i)
  rwa [← hs, sw_sw] at this
end nofin

omit [Fintype V] [Fintype M] [Fintype I] [Fintype K] [Fintype B] in
lemma reparam (G : Y → (X → Y) → ℝ) :
    ((Law.unif Y).E fun z => (U X Y).E fun f => G z f)
      = (U (Ix P X) Y).E fun ω => G (ω .z) (F.prog ω) := by
  have e1 := U_inj _ F.sw_inj fun ω => G (ω .z) fun x => ω (.g x)
  refine Eq.trans ?_ e1
  have hg : Function.Injective (Ix.g : X → Ix P X) := fun _ _ h => by injection h
  rw [U_ext _ hg, Law.E_comm]
  congr 1; funext f
  simp only [hg.extend_apply]
  have : ∀ ω : Wd P X Y, Function.extend Ix.g f ω .z = ω .z := fun ω =>
    Function.extend_apply' _ _ _ (by simp)
  simp only [this]
  rw [pi_update _ Ix.z]; simp

omit [Fintype V] [Fintype M] [Fintype I] [Fintype K] [Fintype B] in
/-- Every seed and oracle have honest values. -/
lemma exists_hon (z : Y) (f : X → Y) : ∃ a, ∀ p, f (F.cell z a p) = a p := by
  obtain ⟨ω, h⟩ := Finite.injective_iff_surjective.1 F.sw_inj
    fun i => match i with | .g x => f x | _ => z
  have hz : ω .z = z := congrFun h .z
  have hf : ∀ x, F.prog ω x = f x := fun x => congrFun h (.g x)
  exact ⟨hv ω, fun p => by rw [← hf, ← hz, prog_cell]⟩

variable {F r}
section sm
omit [Fintype P] [Fintype X] [Fintype V] [Fintype M] [Fintype I]
variable {ms : List M} {sn : Finset X} {ω ω' : Wd P X Y}
lemma Opn.mono {a : P → Y} {p} (h : F.Opn a ms p) (m) : F.Opn a (m :: ms) p :=
  let ⟨q, h1, h2⟩ := h; ⟨q, h1, F.kn_mono _ _ _ _ h2⟩
lemma Good.psi {x} (h : F.Good ω ms x) (y) : F.psi r (ω .z) (hv ω) ms x y = 0 := by
  unfold Frame.psi
  split
  · exact ind_neg fun H => H.2 h.1
  · rename_i i m e
    obtain ⟨q, h1, h2⟩ := h.2
    have := (F.opn _ _ _ _ h1 h2).1
    rw [F.dg_some _ _ _ e, F.dm_kn] at this
    exact if_pos this
lemma idl_cases (ω : Wd P X Y) (ms x) : F.Good ω ms x ∨ F.idl ω ms x = ω (.g x) := by
  unfold idl
  split_ifs with h
  · exact Or.inr rfl
  · by_cases h1 : F.Hon (ω .z) (hv ω) x
    · exact Or.inl ⟨h1, by_contra fun h2 => h ⟨h1, h2⟩⟩
    · exact Or.inr (by rw [prog, src, if_neg h1])
lemma psi_nonneg (z) (a : P → Y) (ms x y) : 0 ≤ F.psi r z a ms x y := by
  unfold psi; split
  · exact ind_nonneg _
  · split_ifs; exacts [le_rfl, cov_nonneg _ _]
lemma Dl_congr {a b : P → Y} (i) : ∀ ms : List M,
    (∀ m ∈ ms, b (F.ixp m) = a (F.ixp m) ∧ b (F.dmp m) = a (F.dmp m)) → F.Dl b i ms = F.Dl a i ms
  | [], _ => rfl
  | m :: ms, h => by
      simp only [Dl, h m (by simp), Dl_congr i ms fun m' hm => h m' (by simp [hm])]
lemma mem_Dl (a : P → Y) {m} : ∀ ms : List M, m ∈ ms → a (F.dmp m) ∈ F.Dl a (F.rI (a (F.ixp m))) ms
  | m' :: ms, h => by
      by_cases h1 : m ∈ ms
      · have := mem_Dl a ms h1
        simp only [Dl]; split_ifs <;> simp [this]
      · have : m = m' := by simpa [h1] using h
        subst this; simp [Dl, h1]
lemma len_Dl (a : P → Y) (i) : ∀ ms : List M,
    (F.Dl a i ms).length = (ms.toFinset.filter fun m => F.rI (a (F.ixp m)) = i).card
  | [] => rfl
  | m :: ms => by
      have := len_Dl a i ms
      simp only [Dl, List.toFinset_cons, filter_insert]
      by_cases h1 : m ∈ ms <;> by_cases h2 : F.rI (a (F.ixp m)) = i <;> simp [h1, h2, this]
lemma Sm.hv (h : F.Sm ms sn ω ω') (p) (hp : F.Kn (hv ω) ms p) : hv ω' p = hv ω p := h (.h p) hp
lemma Sm.kn (h : F.Sm ms sn ω ω') (p) : F.Kn (Graph.hv ω') ms p ↔ F.Kn (Graph.hv ω) ms p :=
  F.kn_sm _ _ _ h.hv p
lemma Sm.opn (h : F.Sm ms sn ω ω') (p) : F.Opn (Graph.hv ω') ms p ↔ F.Opn (Graph.hv ω) ms p := by
  simp only [Opn, h.kn]
lemma Sm.symm (h : F.Sm ms sn ω ω') : F.Sm ms sn ω' ω := fun i hi => by
  refine (h i ?_).symm
  cases i <;> first | exact hi | exact (h.kn _).1 hi
lemma Sm.of_cons {m} (h : F.Sm (m :: ms) sn ω ω') : F.Sm ms sn ω ω' := fun i hi => by
  refine h i ?_
  cases i <;> first | exact hi | exact F.kn_mono _ _ _ _ hi
lemma Sm.of_insert {x} (h : F.Sm ms (insert x sn) ω ω') : F.Sm ms sn ω ω' := fun i hi => by
  refine h i ?_
  cases i <;> first | exact hi | exact mem_insert_of_mem hi
lemma Sm.good (h : F.Sm ms sn ω ω') {x} (g : F.Good ω ms x) :
    F.Good ω' ms x ∧ F.prog ω' x = F.prog ω x := by
  obtain ⟨q, h1, h2⟩ := g.2
  obtain ⟨a, b⟩ := F.opn _ _ _ _ h1 h2
  have c : F.Hon (ω' .z) (Graph.hv ω') x := g.1.trans (b _ _ _ h.hv).symm
  exact ⟨⟨c, (h.opn _).2 g.2⟩, by rw [prog, prog, src, src, if_pos c, if_pos g.1]; exact h.hv _ a⟩
lemma Sm.idl {x} (h : F.Sm ms sn ω ω') (hx : x ∈ sn) : F.idl ω' ms x = F.idl ω ms x := by
  by_cases g : F.Good ω ms x
  · obtain ⟨a, b⟩ := h.good g
    rw [Frame.idl, Frame.idl, if_neg fun H => H.2 a.2, if_neg fun H => H.2 g.2, b]
  · rw [(idl_cases ω ms x).resolve_left g,
      (idl_cases ω' ms x).resolve_left fun g' => g (h.symm.good g').1]
    exact h (.g x) hx
lemma Sm.HR {x y} (h : F.Sm ms sn ω ω') (H : ¬ F.bad ω ms x ∧ F.HR ω ms x ∧ y = F.prog ω x) :
    ¬ F.bad ω' ms x ∧ F.HR ω' ms x ∧ y = F.prog ω' x := by
  obtain ⟨hb, H, rfl⟩ := H
  obtain ⟨a, b⟩ := h.good ⟨H.1, by_contra fun c => hb ⟨H.1, c⟩⟩
  refine ⟨fun c => c.2 a.2, ⟨a.1, H.2.imp id fun ⟨m, h1, h2⟩ => ⟨m, h1, ?_⟩⟩, b.symm⟩
  rwa [h.hv _ ((F.ix_kn ..).2 h1)]
lemma Sm.update (ω : Wd P X Y) {i} (hi : ¬ F.Known ω ms sn i) (y : Y) :
    F.Sm ms sn ω (Function.update ω i y) := fun j hj =>
  Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _
end sm
end Frame
end Graph
end PlainSigFloors
