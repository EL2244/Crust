import Vrf.Symmetric.Crate.Proof.Tables
/-! # The predictor's run beside real proofs, as a player against the proof system -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Vrf.Core Function Vole Vole.Cipher Nizk
open Qrom hiding fixed_map
open Common hiding right
open Keys (Key)
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {In : Type} {u : Setting} {α : Type}

abbrev Asking (In : Type) (u : Setting) := Asker (Ans expand In) (V (params In u)) (St In) Unit (Proof (ops (params In u)))
abbrev Tell (In : Type) (u : Setting) := Ask.Reply (S := St In) (W := Unit) (Ans expand In) (V (params In u)) (Proof (ops (params In u)))
def pointOf (pk : PK) (x : In) : Asking In u Block := call (R := Tell In u) (.other (.inr (pk, x)))
def lifts : (c : Oracle In u) → Asking In u (Oracles In u c) | .inl g => call (R := Tell In u) (.other g) | .inr z => call (R := Tell In u) (.hash z)
variable (n : ℕ) (k : Key) (pk : PK) (d : Data)
def desk : (c : Oracle In u ⊕ In ⊕ In × Block) → List In → Asking In u (Inner In u c × List In)
  | .inl c, X => (·, X) <$> lifts c
  | .inr (.inl x), X => do
    let h ← pointOf pk x; let s : St In := ⟨pk, x, fn k h, d, h, ()⟩
    (fun π => ((s, π), x :: X)) <$> call (R := Tell In u) (.prove s ())
  | .inr (.inr g), X => (fun h => (decide (fn k h = g.2), X)) <$> pointOf pk g.1
def verdict (r : List (In × Block) × List In) : Asking In u Prop :=
  anyOf (r.1.take n) fun g => (fun h => g.1 ∉ r.2 ∧ fn k h = g.2) <$> pointOf pk g.1
def finder (t : Own In) (A : Foe In u) : Asking In u Prop := (watched pk t A).serve (desk k pk d) [] >>= verdict n k pk
def commits (s : Math.Bits 128) : World (Ans expand In) (V (params In u)) (PK × Key) := (·, k) <$> run (shared _) (expand.commit _ s k)
attribute [local irreducible] NoDraw in
theorem commits_plain (s) : NoDraw (commits (In := In) (u := u) k s) :=
  Hop.noDraw_map _ (plain_run expand (shared (params In u)) (Sum.rec (fun _ => Hop.noDraw_call _) (·.elim)) (plain_commit expand _ plain_stream plain_stream s k))
theorem commit_calls {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} {e : (z : Z') → Prog Z V (V' z)} 
    (he : ∀ z, NoDraw (e z)) (h₁ : ∀ d, NoDraw (X.x₁ d)) (h₂ : ∀ d, NoDraw (X.x₂ d)) {m : Z → Bool} {j : ℕ}
    (c₁ : ∀ d, Law.Calls m ((X.x₁ d).via e) j) (c₂ : ∀ d, Law.Calls m ((X.x₂ d).via e) j) (s) :
    Law.Calls (Sum.elim (fun _ => false) m) ((·, k) <$> run (In := In) e (X.commit _ s k)) (2 * j) :=
  keygen_calls (he := he) (h₁ := h₁) (h₂ := h₂) c₁ c₂ s (PMF.mem_support_uniformOfFintype _) k (PMF.mem_support_uniformOfFintype _)
attribute [local irreducible] NoDraw in
theorem commits_free (s) (m : Z (params In u) → Bool) (j) (h : ∀ c, (m (.inr (.inr c))).toNat ≤ j) :
    Law.Calls (Sum.elim (fun _ => false) m) (commits k s) (640 * j) :=
  lawCalls_mono (commit_calls k (X := expand) (e := shared (params In u)) (Sum.rec (fun _ => Hop.noDraw_call _) (·.elim)) plain_stream plain_stream
    (stream_calls _ m j h) (stream_calls _ m j h) s) (by omega)
attribute [local irreducible] NoDraw Law.Calls in
theorem quiet (pk s) : (NoDraw ((frameOf In u).read pk) ∧ Law.Calls (Sum.elim (fun _ => false) isSalt) ((frameOf In u).read pk) 0) ∧
    NoDraw (commits (In := In) (u := u) k s) ∧ Law.Calls (Sum.elim (fun _ => false) isSalt) (commits (In := In) (u := u) k s) 0 :=
  ⟨⟨(frameOf In u).plain.1 pk, read_free isSalt 0 (fun _ => le_rfl) pk⟩, commits_plain k s, commits_free k s isSalt 0 fun _ => le_rfl⟩
def player [Fintype In] [Fintype (St In)] (A : Foe In u) (s : Math.Bits 128) : Asking In u Prop := do
  let y ← (commits k s).via lifts; let d ← ((frameOf In u).read y.1).via lifts; let t ← sample (unif (Own In)); finder n k y.1 d t A
def Wins (side : Table (Ans expand In)) (l : List (In × Block)) (X : List In) : Prop := ∃ g ∈ l.take n, g.1 ∉ X ∧ Good side k pk g
/-- A host on which the side world is the table side. -/
def Sides {σ : Type} (side : Table (Ans expand In)) (H : (c : _) → σ → PMF (Tell In u c × σ)) : Prop := ∀ x l, H (.other x) l = .pure (side x, l)
theorem law_verdict {σ : Type} {side} {H : (c : _) → σ → PMF (Tell In u c × σ)} (h : Sides side H) (r l) :
    lawWith H (verdict n k pk r) l = .pure (Wins n k pk side r.1 r.2, l) := by
  unfold verdict Wins
  induction r.1.take n with
  | nil => simp [anyOf, lawWith]
  | cons g G ih =>
    rw [anyOf, List.foldr_cons, lawWith_seq, lawWith_map, pointOf, lawWith_call, h, PMF.pure_map, PMF.pure_bind, lawWith_seq]
    erw [ih]
    simp [lawWith, Good]
theorem law_finder {σ : Type} {side} {H : (c : _) → σ → PMF (Tell In u c × σ)} (h : Sides side H) (t A l) :
    mean (lawWith H (finder n k pk d t A) l) (fun r => ind r.1) =
      mean (lawWith (fun c (τ : List In × σ) => (lawWith H (desk k pk d c τ.1) τ.2).map fun r => (r.1.1, r.1.2, r.2)) (watched pk t A) ([], l))
        fun r => ind (Wins n k pk side r.1 r.2.1) := by
  rw [finder, lawWith_seq, lawWith_serve, mean_bind, mean_map]
  simp only [law_verdict n k pk h, mean_pure]

variable (side : Table (Ans expand In)) (ω : Ω (params In u)) (T : St In → Dg)
/-- Real proofs under the veil T. -/
def shut : (c : Ask (Hash In) (Z (params In u)) (St In) Unit) → List (St In) → PMF (Tell In u c × List (St In))
  | .other x, L => .pure (side x, L)
  | .hash z, L => .pure (tab (salts (fun s : St In => s ∉ L) T ω) z, L)
  | .prove s _, L => .pure (if Valid s k then proofOf ω k s else none, s :: L)
theorem veiled_shut [Fintype (St In)] (p : Asking In u Prop) :
    mean (fixed (Math.join side (tab ω)) ((veiled (P := params In u) p).via (proving (wit k) (ops _).prove))) ind =
      mean (unif (St In → Dg)) fun T => mean (lawWith (shut k side ω T) p []) fun r => ind r.1 := by
  erw [veiled, via_bind, via_sample, fixed_bind, Math.fixed_sample, mean_bind]
  refine mean_congr _ fun T _ => (congrArg (mean · ind) (Moves.fixed_served ..)).trans ((mean_map ..).trans ?_)
  congr 2; funext c L
  rcases c with x | z | s
  · rfl
  · rcases z with z | z | z
    · cases z <;> try rfl
      next s => by_cases a : s ∈ L <;> simp only [veilHost, veil, shut, tab, salts, a, if_true, if_false, not_true, not_false_iff] <;> rfl
    all_goals rfl
  · simp only [veilHost, shut]
    erw [via_bind, via_call, fixed_bind]
    simp only [proving, wit]
    by_cases a : Valid s k <;> simp only [a, if_true, if_false]
    · exact (congrArg (PMF.bind · _) ((fixed_own ..).trans (fixed_eq_val _ (noDraw_prove (say s) _)))).trans (PMF.pure_bind ..)
    · exact PMF.pure_bind ..
theorem law_lifts {σ : Type} {H : (c : _) → σ → PMF (Tell In u c × σ)} {g : Table (Oracles In u)} {l : σ} {m}
    (h : ∀ c, ¬ m c → lawWith H (lifts c) l = .pure (g c, l)) {p : World (Ans expand In) (V (params In u)) α} (nd : NoDraw p)
    (c : Law.Calls m p 0) : lawWith H (p.via lifts) l = .pure (val g p, l) := by
  induction p with
  | ret => rfl
  | draw => exact nd.elim
  | ask x f ih =>
    have : ¬ m x := fun e => by have := c.1; simp [e] at this
    refine (lawWith_bind ..).trans ?_
    rw [h x this, PMF.pure_bind]
    exact ih _ (nd _) (lawCalls_mono (c.2 _) (Nat.sub_le ..))
theorem shut_lifts (L c) (h : ¬ Sum.elim (fun _ => false) isSalt c) : lawWith (shut k side ω T) (lifts c) L = .pure (Math.join side (tab ω) c, L) := by
  rcases c with c | z
  · exact lawWith_call ..
  · exact (lawWith_call ..).trans (congrArg (fun v => PMF.pure (v, L)) (tab_salts ω _ _ z (by simpa using h)))
variable {k pk d side}
theorem acts (t : Own In) (ok : ∀ x, Valid (st side k pk d x) k) :
    Acts Sum.isLeft (front t) (fun g => call (R := Inner In u) (.inr (.inr g)))
      (fun c (τ : List In × List (St In)) => (lawWith (shut k side ω T) (desk k pk d c τ.1) τ.2).map fun r => (r.1.1, r.1.2, r.2))
      (fun L => (L.map (·.x), L)) (Fit side k pk d) (veiledAns side ω k pk d t) (nextOf side k pk d) (Good side k pk) where
  keeps c L i := by unfold nextOf; split; exacts [List.forall_mem_cons.2 ⟨rfl, i⟩, i]
  still c L h := by rcases c with c | c; exacts [rfl, nomatch h]
  check g L := by simp [lawWith_call, desk, lawWith_map, pointOf, shut, PMF.pure_map, Good]; exact congrArg (fun b => PMF.pure (b, _)) (decide_eq_decide.2 Iff.rfl)
  host c L i := by
    have plain (c : Oracle In u) (h : ¬ Sum.elim (fun _ => false) isSalt c) : lawWith (fun c (τ : List In × List (St In)) =>
        (lawWith (shut k side ω T) (desk k pk d c τ.1) τ.2).map fun r => (r.1.1, r.1.2, r.2))
        ((·, L) <$> call (R := Inner In u) (.inl c)) (L.map (·.x), L) = .pure ((Math.join side (tab ω) c, L), L.map (·.x), L) := by
      rw [lawWith_map, lawWith_call, desk, lawWith_map, shut_lifts _ _ _ _ _ _ h]; simp [PMF.pure_map]
    rcases c with (c | z) | (e | a | p)
    · rcases c with c | (z | z); exact plain _ (by simp); swap; exact plain _ (by simp [isSalt])
      cases z <;> try exact plain _ (by simp [isSalt])
      next a =>
        simp only [front, veiledAns, nextOf]
        rcases e : L.find? _ with _ | s
        · rfl
        · simp [lawWith_map, lawWith_call, desk, lifts, shut, PMF.pure_map, tab, salts, List.mem_of_find?_eq_some e]
    · rfl
    · rfl
    · cases a with
      | corrupt => rfl
      | prove j x a =>
        have := ok x
        simp only [front, lawWith_map, lawWith_call, desk, pointOf, lawWith_call_seq, shut, PMF.pure_bind, PMF.pure_map]
        erw [if_pos this]; rfl
    · exact p.elim

/-! ## Counts -/
abbrev wideI : Oracle In u ⊕ In ⊕ In × Block → Bool | .inr (.inl _) => false | _ => true
theorem watched_budget {A : Foe In u} {q d h n} (hA : A.Caps Sum.isLeft 1 q d h) (hn : ∀ k, Law.Calls Sum.isRight (A.tree k).skel n)
    {p : _ → Bool} {x y z : ℕ} (x1 : x ≤ 1) (y1 : y ≤ 1) (hx : ∀ g, (p (.inr (.inr g))).toNat ≤ x) (hy : ∀ c, (p (.inl c)).toNat ≤ y)
    (hz : ∀ c, (p (.inr (.inl c))).toNat ≤ z) (pk t) :
    Budget wideI p 1 (watching (front t) (guess pk) (fun g => call (R := Inner In u) (.inr (.inr g))) (A.tree fun _ => pk) [])
      ((2 * x + y) * q) ((2 * x + y) * d) ((x + y) * h + z * n) := by
  refine budget_watching (check := fun g => call (R := Inner In u) (.inr (.inr g))) x1 y1 (fun g => ⟨rfl, hx g, fun _ => trivial⟩) (fun c L hc => ?_) (fun c L hc => ?_) (hA.2 _)
    (by convert hn (fun _ => pk) using 2 with c; cases c <;> rfl) _
  · have one (c : Oracle In u) : Reads wideI p (call (R := Inner In u) (.inl c)) y := ⟨rfl, hy c, fun _ => trivial⟩
    rcases c with (c | z) | c; swap; exact ⟨pure _, trivial, rfl⟩; swap; cases hc
    rcases c with c | (z | z); exact ⟨_, one _, rfl⟩; swap; exact ⟨_, one _, rfl⟩
    cases z <;> try exact ⟨_, one _, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rcases List.find? _ L with _ | s; exacts [trivial, one _]
  · rcases c with c | (e | a | p); exact (hc rfl).elim; exact ⟨trivial, rfl⟩; swap; exact p.elim
    cases a; exacts [⟨⟨hz _, fun _ => trivial⟩, rfl⟩, ⟨trivial, rfl⟩]
end Vrf.Symmetric.AsconVrf
