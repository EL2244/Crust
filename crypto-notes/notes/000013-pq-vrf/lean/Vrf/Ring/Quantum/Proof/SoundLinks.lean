import Vrf.Ring.Quantum.Proof.SoundCore
import Vrf.Ring.Cipher.Statement.Suite
import Vrf.Ring.Proof.Instance
/-! # The chain of 13 digests, on the blocks of the code's calls -/
noncomputable section
namespace Vrf.Ring.Setup
open Classical Common Qrom Select Vrf.Vole Vrf.Vole.Count Function Fintype Vrf.Ascon
open scoped ENNReal
variable {S : Setup} {ℓ : S.Lanes} {X M A B : Type}

def Hash.one (h : S.z.D) : (S.Hash ℓ X M) := .rest ⟨.one h, by rintro ⟨_ | _, _⟩ <;> nofun⟩
def Hash.chi (h : S.z.D) : (S.Hash ℓ X M) := .rest ⟨.chi h, by rintro ⟨_ | _, _⟩ <;> nofun⟩
def Hash.second (h : S.z.D) (α β : Fin 4 → S.G.K) : (S.Hash ℓ X M) := .rest ⟨.second h α β (), by rintro ⟨_ | _, _⟩ <;> nofun⟩
def Hash.third (h : S.z.D) (a : Fin 8 → S.G.K) (a₀ : S.G.K) : (S.Hash ℓ X M) := .rest ⟨.third h a a₀, by rintro ⟨_ | _, _⟩ <;> nofun⟩
def Hash.leaf (σ : S.z.Salt) (i) (j : Idx (S.G.n i)) (s : S.Seed) : (S.Hash ℓ X M) := .rest ⟨.leaf σ i j s, by rintro ⟨_ | _, _⟩ <;> nofun⟩
def Hash.label (σ : S.z.Salt) (t : Option (S.G.Leaves S.Com)) (e : S.G.E) (l : Vole.Bits (Wire S.c)) : (S.Hash ℓ X M) := .rest ⟨.label σ t e l, by rintro ⟨_ | _, _⟩ <;> nofun⟩
/-- The points that both suites hash. -/
def Hash.common : (S.Hash ℓ X M) → Bool | .rest ⟨.node .., _⟩ | .rest ⟨.leaf .., _⟩ | .rest ⟨.one _, _⟩ | .rest ⟨.chi _, _⟩ => false | _ => true
/-- The model's table. -/
def model (T : Table (S.digests ℓ X M).Ans) : Table (Pt.Ans : S.Point X M → Type) := fun z => val T ((S.digests ℓ X M).run z)
/-- One point for each challenge. -/
def points (T : Table (S.digests ℓ X M).Ans) (σ : S.z.Salt) (f : (S.whole X M).S.First) : Set (Vole.Point (S.whole X M).S) :=
  Set.range fun c => (c, tagsOf (S.whole X M).ops (model T) σ f c (chosen (S.whole X M).ops (model T) σ f))

variable (S X M) in
/-- The inputs of a transcript. -/
structure Ctx where
  (s : Stm (Fin S.N → Block) X M Block) (r : S.z.Sent) (ρ : S.z.D) (σ : S.z.Salt) (f : (S.whole X M).S.First) (d : Fin 8 → S.z.D)
  (h₁ : S.z.D) (α β : Fin 4 → S.G.K) (h₂ : S.z.D) (a : Fin 8 → S.G.K) (a₀ : S.G.K)
namespace Ctx
variable (x : S.Ctx X M) (pts : Stm (Fin S.N → Block) X M Block → Block × Block) (T : Table (S.digests ℓ X M).Ans)
variable (ℓ) in
def point (j : ℕ) : (S.Hash ℓ X M) := if j = 0 then .inner (.inl x.s.root) else if j = 1 then .outer (.inl (x.s.x, x.s.m, x.s.v, x.r)) fun _ => x.ρ
  else if j ≤ 9 then .inner (.inr (Fin.ofNat 8 (j - 2), x.σ, ℓ.lane (Fin.ofNat 8 (j - 2)) x.f.1))
  else if j = 10 then .outer (.inr (x.σ, x.f.2)) x.d else if j = 11 then .second x.h₁ x.α x.β else .third x.h₂ x.a x.a₀
def st : S.St X M := (x.s, pts x.s)
def Line (P : Set (Vole.Point (S.whole X M).S)) (m : Rel.Mat (S := (S.whole X M).S) (S.whole X M).R) : Prop := Rel.LuckyLine (S := (S.whole X M).S) (S.whole X M).R (x.st pts) () P m
def passed (P : Set (Vole.Point (S.whole X M).S)) (m : Rel.Mat (S := (S.whole X M).S) (S.whole X M).R) := Rel.passLine (S := (S.whole X M).S) (S.whole X M).R (x.st pts) () P m x.α x.β
def Chi (P : Set (Vole.Point (S.whole X M).S)) (m : Rel.Mat (S := (S.whole X M).S) (S.whole X M).R) (χ : (S.whole X M).R.NH → S.G.K) : Prop := Rel.LuckyChi (S := (S.whole X M).S) (S.whole X M).R (x.st pts) () (x.passed pts P m) [((), ())] χ
def Last (P : Set (Vole.Point (S.whole X M).S)) (m : Rel.Mat (S := (S.whole X M).S) (S.whole X M).R) (χ : (S.whole X M).R.NH → S.G.K) (c : S.G.Chal) : Prop :=
  LuckyLast (S := (S.whole X M).S) (x.passed pts P m) (Rel.batch (S := (S.whole X M).S) (S.whole X M).R (x.st pts) () [((), ())] χ) x.a x.a₀ c
/-- The digests chain up in the table T. -/
structure Chained (h₃ : S.z.D) : Prop where
  (ring : T (.inner (.inl x.s.root)) = x.ρ) (salt : T (.outer (.inl (x.s.x, x.s.m, x.s.v, x.r)) fun _ => x.ρ) = x.σ)
  (lane : ∀ j, T (.inner (.inr (j, x.σ, ℓ.lane j x.f.1))) = x.d j) (first : T (.outer (.inr (x.σ, x.f.2)) x.d) = x.h₁)
  (second : T (Hash.second x.h₁ x.α x.β) = x.h₂) (third : T (Hash.third x.h₂ x.a x.a₀) = h₃)
end Ctx

variable (u : S.Outputs ℓ X M)
/-- All answers of a block. -/
abbrev Whole (b : S.Hash ℓ X M) : Type := Fin b.calls → u.U b
instance (b : S.Hash ℓ X M) : Fintype (Whole u b) := have := u.finU b; inferInstance
instance (b : S.Hash ℓ X M) : Nonempty (Whole u b) := have := u.neU b; inferInstance
variable (A B) in
/-- Blocks, and further points with answers in B. -/
abbrev Low : (S.Hash ℓ X M) ⊕ A → Type := Two (Whole u) fun _ => B
instance [Fintype B] (z) : Fintype (Low A B u z) := by cases z <;> infer_instance
instance [Nonempty B] (z) : Nonempty (Low A B u z) := by cases z <;> infer_instance
variable [Fintype B] [Nonempty B]
def low (z : (S.Hash ℓ X M) ⊕ A) : PMF (Low A B u z) := unif _
def blk (g : Table (Low A B u)) : Table (S.digests ℓ X M).Ans := fun y => Hash.read y (u.split (Hash.home y) (g (.inl (Hash.home y)))).1
def kind : (S.Hash ℓ X M) ⊕ A → ℕ → Prop
  | .inl (.inner (.inl _)), i => i = 0 | .inl (.outer (.inl _) _), i => i = 1 | .inl (.inner (.inr y)), i => i = y.1 + 2
  | .inl (.outer (.inr _) _), i => i = 10 | .inl (.rest ⟨.second .., _⟩), i => i = 11 | .inl (.rest ⟨.third .., _⟩), i => i = 12
  | _, _ => False
variable (e : S.z.Salt ≃ S.z.D) (key : A → S.z.D)
def head : (z : (S.Hash ℓ X M) ⊕ A) → Low A B u z → S.z.D
  | .inl (.inner _), v | .inl (.outer (.inr _) _), v | .inl (.rest ⟨.second .., _⟩), v | .inl (.rest ⟨.third .., _⟩), v => (u.split _ v).1
  | .inl (.outer (.inl _) _), v => e (u.split _ v).1
  | _, _ => Classical.arbitrary _
def inp : (S.Hash ℓ X M) ⊕ A → S.z.D
  | .inl (.rest ⟨.second h .., _⟩) | .inl (.rest ⟨.third h .., _⟩) | .inl (.rest ⟨.one h, _⟩) | .inl (.rest ⟨.chi h, _⟩)
  | .inl (.rest ⟨.grind h _, _⟩) => h
  | .inr a => key a
  | _ => Classical.arbitrary _
def input (i : ℕ) : (S.Hash ℓ X M) ⊕ A → S.z.D
  | .inl (.outer (.inl _) d) => d ⟨0, Nat.one_pos⟩
  | .inl (.outer (.inr b) d) => if i = 1 then e b.1 else d (Fin.ofNat 8 (i - 2))
  | z => inp key z
def nxt (i : ℕ) : ℕ := if i = 0 then 1 else if i ≤ 9 then 10 else i + 1
def marked : (S.Hash ℓ X M) ⊕ A → Bool | .inl (.rest ⟨.leaf .., _⟩) | .inl (.rest ⟨.label .., _⟩) => true | _ => false

/-- How a suite reads the answers of the hashes from the blocks and the further points. -/
structure Way where
  (tab : Table (Low A B u) → Table (S.digests ℓ X M).Ans) (one chi : S.z.D → (S.Hash ℓ X M) ⊕ A)
  one_at : ∀ h, one h = .inl (Hash.one h) ∨ ∃ a, key a = h ∧ one h = .inr a
  chi_at : ∀ h, chi h = .inl (Hash.chi h) ∨ ∃ a, key a = h ∧ chi h = .inr a
  plain : ∀ g (y : S.Hash ℓ X M), y.common → tab g y = blk u g y
  leaf : ∀ g g' σ i j s, g' (.inl (Hash.leaf σ i j s)) = g (.inl (Hash.leaf σ i j s)) → tab g' (Hash.leaf σ i j s) = tab g (Hash.leaf σ i j s)
  one_in : ∀ g g' h, g' (one h) = g (one h) → tab g' (Hash.one h) = tab g (Hash.one h)
  chi_in : ∀ g g' h, g' (chi h) = g (chi h) → tab g' (Hash.chi h) = tab g (Hash.chi h)
  line : ∀ g h (E : Rel.Mat (S := (S.whole X M).S) (S.whole X M).R × (S.whole X M).R.Ch → Prop), mean (low u (one h)) (fun v => ind (E (tab (update g (one h) v) (Hash.one h)))) ≤
    .ofReal (3 / 2 * portion E)
  weigh : ∀ g h (E : ((S.whole X M).R.NH → S.G.K) → Prop), mean (low u (chi h)) (fun v => ind (E (tab (update g (chi h) v) (Hash.chi h)))) ≤
    .ofReal (3 / 2 * portion E)
variable {u key} (Y : Way (B := B) u key) (pts : Stm (Fin S.N → Block) X M Block → Block × Block) (st : (S.Hash ℓ X M) ⊕ A → ℕ)
def Way.Luck (g : Table (Low A B u)) (x : S.Ctx X M) (k : (S.Hash ℓ X M) ⊕ A) : Prop :=
  let T := Y.tab g; let P := points T x.σ x.f; let h := inp key k
  (st k = 11 ∧ k = Y.one h ∧ x.Line pts P (T (Hash.one h)).1) ∨
  (st k = 12 ∧ k = Y.chi h ∧ k ≠ Y.one x.h₁ ∧ x.Chi pts P (T (Hash.one x.h₁)).1 (T (Hash.chi h))) ∨
  (st k = 13 ∧ ∃ i, k = .inl (Hash.grind h i) ∧ (T (Hash.grind h i)).val < S.z.num ∧
    x.Last pts P (T (Hash.one x.h₁)).1 (T (Hash.chi x.h₂)) (T (Hash.delta h i))) ∨
  (st k = 0 ∧ ∃ α β, k = .inl (Hash.second h α β) ∧ T (Hash.second h α β) = h)
def Way.links : Select.Chain (Low A B u) ((S.Hash ℓ X M) ⊕ A) fun _ : Fin 13 => S.z.D where
  cell := id
  uses k i := i.val < st k
  kind z i := kind z i
  digest _ := head u e
  want i m k := input e key i (if h : nxt i < st k ∧ nxt i < 13 then m ⟨_, h.2⟩ else k)
  lucky g m k := ∃ x : S.Ctx X M, (∀ j : Fin 13, j.val < st k → m j = .inl (x.point ℓ j)) ∧ Y.Luck pts st g x k
instance (k) : Fintype ((Y.links e pts st).Cell k) := Fintype.subtypeEq k

omit [Fintype B] [Nonempty B] in
theorem kind_point (x : S.Ctx X M) {j} (h : j < 13) : kind (A := A) (.inl (x.point ℓ j)) j := by
  interval_cases j <;> rfl
omit [Fintype B] [Nonempty B] in
theorem kind_one {z : (S.Hash ℓ X M) ⊕ A} {i j} (a : kind z i) (b : kind z j) : i = j := by
  unfold kind at a; split at a <;> first | exact a.trans b.symm | exact a.elim
theorem Way.apart : (Y.links e pts st).Apart := fun _ _ _ a b => Fin.ext (kind_one a b)
omit [Fintype B] [Nonempty B] in
/-- Contexts with the same points agree. -/
theorem agree {x x' : S.Ctx X M} {n} (h : ∀ j < n, x.point ℓ j = x'.point ℓ j) (l : 11 ≤ n) : x.s = x'.s ∧ x.σ = x'.σ ∧ x.f = x'.f ∧
    (12 ≤ n → x.h₁ = x'.h₁ ∧ x.α = x'.α ∧ x.β = x'.β) ∧ (13 ≤ n → x.h₂ = x'.h₂ ∧ x.a = x'.a ∧ x.a₀ = x'.a₀) := by
  have h0 := Sum.inl.inj (Nizk.Digests.Pt.inner.inj (h 0 (by omega)))
  have h1 := Sum.inl.inj (Nizk.Digests.Pt.outer.inj (h 1 (by omega))).1
  have h2 := Sum.inr.inj (Nizk.Digests.Pt.outer.inj (h 10 (by omega))).1
  refine ⟨?_, congrArg Prod.fst h2, Prod.ext (ℓ.inj _ _ fun j => ?_) (Prod.mk.inj h2).2, fun l => ?_, fun l => ?_⟩
  · obtain ⟨⟨_, _, _, _⟩⟩ := x; obtain ⟨⟨_, _, _, _⟩⟩ := x'
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl, -⟩ := h1; cases h0; rfl
  · have := h (j + 2) (by omega)
    simp only [Ctx.point, show j.val + 2 ≤ 9 by omega, if_true, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, if_false,
      show j.val + 2 ≠ 1 by omega, Nat.add_sub_cancel, Fin.ofNat_val_eq_self] at this
    exact congrArg (·.2.2) (Sum.inr.inj (Nizk.Digests.Pt.inner.inj this))
  · have := Pt.second.inj (congrArg Subtype.val (Nizk.Digests.Pt.rest.inj (h 11 l)))
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  · exact Pt.third.inj (congrArg Subtype.val (Nizk.Digests.Pt.rest.inj (h 12 l)))
variable {Y pts st}
theorem Way.Luck.congr {g x x' k} (h : ∀ j < st k, x.point ℓ j = x'.point ℓ j) (l : Y.Luck pts st g x k) : Y.Luck pts st g x' k := by
  cases x; cases x'
  rcases l with l | l | l | l
  · obtain ⟨rfl, rfl, rfl, -⟩ := agree h l.1.ge; exact .inl l
  · obtain ⟨rfl, rfl, rfl, b, -⟩ := agree h (by omega); obtain ⟨rfl, rfl, rfl⟩ := b l.1.ge; exact .inr (.inl l)
  · obtain ⟨rfl, rfl, rfl, b, c⟩ := agree h (by omega); obtain ⟨rfl, rfl, rfl⟩ := b (by omega); obtain ⟨rfl, rfl, rfl⟩ := c l.1.ge
    exact .inr (.inr (.inl l))
  · exact .inr (.inr (.inr l))
theorem Way.Luck.last {g x k} (l : Y.Luck pts st g x k) : marked k = false ∧ ∀ i < st k, ¬ kind k i := by
  have a (h) : marked (Y.one h) = false ∧ ∀ i, ¬ kind (Y.one h) i := by
    rcases Y.one_at h with e | ⟨_, _, e⟩ <;> rw [e] <;> exact ⟨rfl, fun _ => id⟩
  have b (h) : marked (Y.chi h) = false ∧ ∀ i, ¬ kind (Y.chi h) i := by
    rcases Y.chi_at h with e | ⟨_, _, e⟩ <;> rw [e] <;> exact ⟨rfl, fun _ => id⟩
  rcases l with ⟨_, e, -⟩ | ⟨_, e, -⟩ | ⟨_, _, e, -⟩ | ⟨z, _, _, e, -⟩
  · rw [e]; exact ⟨(a _).1, fun i _ => (a _).2 i⟩
  · rw [e]; exact ⟨(b _).1, fun i _ => (b _).2 i⟩
  · rw [e]; exact ⟨rfl, fun _ _ => id⟩
  · exact ⟨by rw [e]; rfl, fun i l => by omega⟩
theorem split_law (b : S.Hash ℓ X M) : (low (A := A) (B := B) u (.inl b)).map (fun v => (u.split b v).1) = unif b.Read := by
  have := u.finE b; have := u.neE b
  refine Eq.trans ?_ ((PMF.map_comp (u.split b) _ Prod.fst).symm.trans ((congrArg _ (unif_map_equiv (u.split b))).trans ?_))
  · rfl
  · rw [unif_prod, PMF.map_bind]; simp only [PMF.map_comp]
    exact (congrArg _ (funext fun a => PMF.map_const _ a)).trans (PMF.bind_pure _)
theorem head_law {z : (S.Hash ℓ X M) ⊕ A} {i} (h : kind z i) : marked z = false ∧ (low (B := B) u z).map (head u e z) = unif S.z.D := by
  unfold kind at h; split at h
  any_goals exact ⟨rfl, (split_law _).trans (by congr!)⟩
  · refine ⟨rfl, (PMF.map_comp _ _ e).symm.trans ((congrArg _ (split_law _)).trans ?_)⟩
    exact Eq.trans (by congr!) (unif_map_equiv e)
  · exact h.elim
theorem single (k : (S.Hash ℓ X M) ⊕ A) (g) (φ : Table (Low A B u) → ℝ≥0∞) :
    mean (tables fun z : (Y.links e pts st).Cell k => low u z.1) (fun w => φ ((Y.links e pts st).put g k w)) =
      mean (low u k) fun v => φ (update g k v) := by
  refine Eq.trans ?_ ((congrArg (mean · _) (tables_eval (fun z : (Y.links e pts st).Cell k => low u z.1) ⟨k, rfl⟩)).symm.trans
    (Common.mean_map ..)).symm
  refine congrArg _ (funext fun w => congrArg φ (funext fun y => ?_))
  by_cases h : y = k
  · subst h; rw [update_self]; exact dif_pos rfl
  · rw [update_of_ne h]; exact dif_neg h
theorem Way.links_ok {ε : ℝ} (rare : ∀ g x k, mean (low u k) (fun v => ind (Y.Luck pts st (update g k v) x k)) ≤ .ofReal ε) :
    (Y.links e pts st).Ok (low u) (fun k => !marked k) ε where
  counts z i h := ⟨by simp [Way.links, (head_law (B := B) (u := u) e h).1], (head_law e h).2, fun _ => id⟩
  later i m m' k h := congrArg (input e key i) (dite_congr rfl (fun l => h _ l.1 (by
    change i.val < nxt i; unfold nxt; split_ifs <;> omega)) fun _ => rfl)
  used g m m' k h := fun ⟨x, a, l⟩ => ⟨x, fun j b => (h j b).symm.trans (a j b), l⟩
  last g m k := fun ⟨x, a, l⟩ => ⟨by simp [l.last.1], fun i hi c => l.last.2 i hi (by
    rw [← show m i = k from c, a i hi]; exact kind_point x i.2)⟩
  rare g m k := by
    refine (single e k g fun g => ind ((Y.links e pts st).lucky g m k)).trans_le ?_
    by_cases h : ∃ x : S.Ctx X M, ∀ j : Fin 13, j.val < st k → m j = .inl (x.point ℓ j)
    · obtain ⟨x, hx⟩ := h
      refine (mean_mono _ fun w _ => ind_mono fun ⟨x', a, l⟩ => l.congr fun j b => ?_).trans (rare g x k)
      have : st k ≤ 13 := by rcases l with l | l | l | l <;> omega
      exact Sum.inl.inj ((a ⟨j, by omega⟩ b).symm.trans (hx ⟨j, by omega⟩ b))
    · exact (mean_le _ fun w _ => (ind_neg fun ⟨x, a, _⟩ => h ⟨x, a⟩).le).trans zero_le
/-- The digest at link i of a chained context. -/
def Ctx.digest (x : S.Ctx X M) (h₃ : S.z.D) (i : ℕ) : S.z.D := if i = 0 then x.ρ else if i = 1 then e x.σ else
  if i ≤ 9 then x.d (Fin.ofNat 8 (i - 2)) else if i = 10 then x.h₁ else if i = 11 then x.h₂ else h₃
theorem Way.head_point {g} {x : S.Ctx X M} {h₃} (c : x.Chained (Y.tab g) h₃) {i} (l : i < 13) :
    head u e (.inl (x.point ℓ i)) (g (.inl (x.point ℓ i))) = x.digest e h₃ i := by
  have lane (j) := (Y.plain g _ rfl).symm.trans (c.lane j)
  interval_cases i
  · exact (Y.plain g _ rfl).symm.trans c.ring
  · exact congrArg e ((Y.plain g _ rfl).symm.trans c.salt)
  iterate 8 exact lane _
  · exact (Y.plain g _ rfl).symm.trans c.first
  · exact (Y.plain g _ rfl).symm.trans c.second
  · exact (Y.plain g _ rfl).symm.trans c.third
omit [Fintype B] [Nonempty B] in
theorem input_point (x : S.Ctx X M) (h₃) {i} (l : i < 12) : input e key i (.inl (x.point ℓ (nxt i))) = x.digest e h₃ i := by
  interval_cases i <;> rfl
theorem Way.hit {g} {x : S.Ctx X M} {h₃ k} (c : x.Chained (Y.tab g) h₃) (l : Y.Luck pts st g x k) (i₁ : st k = 11 → inp key k = x.h₁)
    (i₂ : st k = 12 → inp key k = x.h₂) (i₃ : st k = 13 → inp key k = h₃) :
    (Y.links e pts st).Hit g (fun j => .inl (x.point ℓ j)) k := by
  refine ⟨fun i hi => ⟨kind_point x i.2, (Y.head_point e c i.2).trans ?_⟩, x, fun _ _ => rfl, l⟩
  change _ = input e key i (dite _ _ _)
  change i.val < st k at hi
  split_ifs with a
  · exact (input_point e x h₃ (by have := a.2; unfold nxt at this; split_ifs at this <;> omega)).symm
  · have ki : input e key i k = inp key k := by
      have := l.last.2
      rcases k with (_ | ⟨_ | _, _⟩ | _) | _ <;> first | rfl | exact (this _ (by rcases l with l | l | l | l <;> omega) rfl).elim
    rw [ki]
    have n : st k ≤ 13 ∧ 11 ≤ st k := by rcases l with l | l | l | l <;> omega
    have : i.val + 1 = st k := by unfold nxt at a; split_ifs at a <;> omega
    obtain ⟨i, hi'⟩ := i
    obtain rfl | rfl | rfl : i = 10 ∨ i = 11 ∨ i = 12 := by simp only at this; omega
    exacts [(i₁ this.symm).symm, (i₂ this.symm).symm, (i₃ this.symm).symm]
end Vrf.Ring.Setup
