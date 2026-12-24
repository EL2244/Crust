import Vrf.Ring.Quantum.Proof.Hide.Laws
import Vrf.Ring.Quantum.Proof.Hide.Veil
/-! # On tables of their own, prover and simulator differ at hidden nodes and leaves alone -/
noncomputable section
namespace Vrf.Ring.Hide
open Classical Common Common.Subgaussian Vrf.Ascon Vrf.Vole Vrf.Nizk Vrf.Qrom Vrf.Late Function Gadget Shape Setup Fintype
open scoped ENNReal
attribute [local implicit_reducible] Vole.hashed hashedFaker wholeOps wholeFaker wholeTree Vole.digests Vole.plain Setup.digests kinds
variable {S : Setup} {ℓ : S.Lanes} {X M : Type} {s : Req S X M} {x : Draw S X M} {u : (S.whole X M).Rest}
theorem off_lift (μ : Model ℓ X M) (A : Marks S X M) (T : Slate ℓ X M) {z : S.Point X M} (a : used z) (n : ∀ σ, ¬ (z.isTree σ ∨ z.isLabel σ)) :
    μ.pts (fill (lift A) T) z = μ.pts T z :=
  μ.pts_via (Q := fun b => ¬ b.isTree ∧ ¬ b.isLabel) (fun b h => by
    rcases b with ⟨_ | _ | ⟨z, _⟩, _⟩ <;> try rfl
    cases z <;> first | rfl | exact (h.1 trivial).elim | exact (h.2 trivial).elim) (by
    cases z with
    | first s => cases s; exacts [⟨fun _ _ => ⟨id, id⟩, fun _ => ⟨id, id⟩⟩, a]
    | node | leaf => exact (n _ (.inl rfl)).elim
    | label => exact (n _ (.inr rfl)).elim
    | _ => first | exact ⟨⟨id, id⟩, fun _ => ⟨id, id⟩⟩ | exact fun _ _ => ⟨id, id⟩ | exact a)
theorem on_lift (far : Blocked ℓ X M) {A : Marks S X M} (hA : ∀ σ p s, A (.node σ p s) ≠ none → p ∈ S.tree.1.nodes ++ S.tree.2.nodes)
    (T : Slate ℓ X M) {σ} {z : S.Point X M} (n : z.isTree σ ∨ z.isLabel σ) :
    (hashedModel far).pts (fill (lift A) T) z = fill A ((hashedModel far).pts T) z := by
  cases z with
  | node σ' p s =>
    rw [Late.fill, Model.pts_rest _ _ (.node ..) trivial, Model.pts_rest _ _ (.node ..) trivial]
    by_cases m : p ∈ S.tree.1.nodes ++ S.tree.2.nodes
    · exact (blockOf_near far _ (b := rest (.node σ' p s) trivial) m id).trans (congrArg (A (.node σ' p s)).getD (blockOf_near far T (b := rest (.node σ' p s) trivial) m id).symm)
    · rw [show A (.node σ' p s) = none from by_contra fun c => m (hA _ _ _ c)]
      exact (dif_neg m).trans (Eq.symm (dif_neg m))
  | leaf σ' i j s =>
    rw [Late.fill, Model.pts_rest _ _ (.leaf ..) trivial, Model.pts_rest _ _ (.leaf ..) trivial]
    exact (blockOf_near far _ (b := rest (.leaf σ' i j s) trivial) trivial id).trans (congrArg (A (.leaf σ' i j s)).getD (blockOf_near far T (b := rest (.leaf σ' i j s) trivial) trivial id).symm)
  | label => rw [Late.fill, Model.pts_label, Model.pts_label]; rfl
  | _ => exact n.elim False.elim False.elim
def onTree (b : Spot ℓ X M) : Prop := b.isTree ∨ b.isLabel
theorem fill_plan (h P) (T : Slate ℓ X M) (b : Spot ℓ X M) (n : ¬ b.isLast) : fill (planAt h P) T b = T b := by
  rcases b with ⟨_ | _ | ⟨z, _⟩, _⟩ <;> try rfl
  cases z <;> first | rfl | exact (n trivial).elim
theorem hid_node {σ g σ' p a} (h : hid s σ x u g (.node σ' p a) ≠ none) : p ∈ S.tree.1.nodes ++ S.tree.2.nodes := by
  obtain ⟨p', m, e⟩ := Whole.hidden_shut (F := S.whole X M) (σ := σ) (c := chal X M x.2.1) (o := x.2.2.1) (u := u) (z := .node σ' p a)
    fun n => h (congrArg (Option.or · none) n)
  cases e
  exact (Whole.shut_parts _).subset (List.mem_append_left _ m)
theorem rare_hid (s : Req S X M) (σ x g) (b : Spot ℓ X M) :
    mean (unif (S.whole X M).Rest) (fun u => ind (¬ lift (hid s σ x u g) b = none)) ≤ .ofReal (1 / card S.Seed) := by
  rcases b with ⟨_ | _ | ⟨z, p⟩, n⟩
  · exact ((mean_ind_eq_zero ..).2 fun _ _ h => h rfl).trans_le zero_le
  · exact ((mean_ind_eq_zero ..).2 fun _ _ h => h rfl).trans_le zero_le
  · have := Whole.rest_hit (F := S.whole X M) σ (chal X M x.2.1) x.2.2.1 z
    refine le_trans (mean_ind_mono _ fun u _ ne => ⟨(unseen s σ x g).1, ?_⟩) this
    cases z <;> first | exact ne | exact (ne rfl).elim
variable (s x u) in
/-- The prover's coins that the page and the hidden seeds u explain. -/
def coinsOf (g : Pts S X M) : Coins S X M := let σ := faker.σ s x g
  (x.1, (Whole.hidden (F := S.whole X M) σ (chal X M x.2.1) x.2.2.1 u).1, (unseen s σ x g).2.1)
variable (hb : S.z.binds = false) (hS : S.G.Exact) (hβ : LinearIndependent (ZMod 2) S.β)
include hb hS hβ
theorem agree_on {g g' : Pts S X M} {i} (hf : found X M x.2.1 = some (i, chal X M x.2.1))
    (len : x.2.2.1.length = Whole.size (F := S.whole X M) (chal X M x.2.1))
    (hT : ∀ z, z.isTree (faker.σ s x g) → g' z = fill (hid s (faker.σ s x g) x u g) g z)
    (hL : ∀ z, z.isLabel (faker.σ s x g) → g' z = fill (lack s (faker.σ s x g) x g) g z)
    (hs : g (.salt s.1.1 x.1) = g' (.salt s.1.1 x.1)) (hJ : ∀ z, Link z → g z = g' z) :
    prover.ys s (coinsOf s x u g) g' = faker.ys s x g ∧ ((∀ i, g' (.grind (faker.h₃ s x g) i) = (x.2.1 i).1 ∧
      g' (.delta (faker.h₃ s x g) i) = (x.2.1 i).2) → proved s (coinsOf s x u g) g' = some (shown (pageAt s x g i))) := by
  have nd (z) (n : Pt.isNode (faker.σ s x g) z) : g' z =
      fill (Whole.hidden (F := S.whole X M) (faker.σ s x g) (chal X M x.2.1) x.2.2.1 u).2 g z := (hT z (Kit.node_tree n)).trans (by
    cases z <;> first | exact n.elim | exact congrArg (Option.getD · _) Option.or_none)
  obtain ⟨a, b⟩ := faker_keep (s := s) (x := x) hb hs hJ (congrArg (Option.getD · default)
      ((Whole.regrow_off (F := S.whole X M) _ _ _ x.2.2.1 u).2 g' g fun z h => (nd z h.1).trans (Kit.fill_none h.2)))
    (fun i j n => ((hT (.leaf ..) rfl).trans (Kit.fill_none (if_neg fun c => n c.2.1))).symm)
    fun k => ((hL (.label ..) rfl).trans (Kit.fill_none (if_neg fun c => s.cut_ne (by simpa using c.2.2)))).symm
  have := agree_same (s := s) (g := g') hb hS hβ hf len u
  rw [← b, ← a] at this
  have c := this (fun z v e => (nd z (by
      obtain ⟨p, -, rfl⟩ := Whole.hidden_shut (F := S.whole X M) (e ▸ Option.some_ne_none v); rfl)).trans (congrArg (Option.getD · _) e))
    (fun i => (hT (.leaf ..) rfl).trans (congrArg (Option.getD · _) (if_pos ⟨rfl, rfl, rfl⟩)))
    fun k => (hL (.label ..) rfl).trans (congrArg (Option.getD · _) (if_pos ⟨rfl, rfl, rfl⟩))
  exact ⟨c.1, fun h => c.2 (by rw [show (pageAt s x g i).v.h = _ from seen_h hb ..]; exact h)⟩
omit hb hS hβ
variable (far : Blocked ℓ X M)
variable (s x u) in
/-- The table with the hidden entries, and then with the plan. -/
def sown (T : Slate ℓ X M) : Slate ℓ X M := let g := (hashedModel far).pts T; let σ := faker.σ s x g
  fill (lift (hid s σ x u g)) (fill (lift (lack s σ x g)) T)
variable (s x u) in
def planted (T : Slate ℓ X M) : Slate ℓ X M := fill (planAt (faker.h₃ s x ((hashedModel far).pts T)) x.2.1) (sown s x u far T)
include hb hS hβ
theorem agree_sown {i} (hf : found X M x.2.1 = some (i, chal X M x.2.1)) (len : x.2.2.1.length = Whole.size (F := S.whole X M) (chal X M x.2.1))
    {T T' : Slate ℓ X M} (h : ∀ b, ¬ b.isLast → T' b = sown s x u far T b) : let g := (hashedModel far).pts T; let g' := (hashedModel far).pts T'
    prover.ys s (coinsOf s x u g) g' = faker.ys s x g ∧ ((∀ i, g' (.grind (faker.h₃ s x g) i) = (x.2.1 i).1 ∧
      g' (.delta (faker.h₃ s x g) i) = (x.2.1 i).2) → proved s (coinsOf s x u g) g' = some (shown (pageAt s x g i))) := by
  intro g g'
  have at' (z) (n : Pt.isTree (faker.σ s x g) z ∨ Pt.isLabel (faker.σ s x g) z) :
      g' z = fill (hid s (faker.σ s x g) x u g) (fill (lack s (faker.σ s x g) x g) g) z :=
    (off_last _ h (by rcases n with n | n <;> cases z <;> first | exact n.elim | trivial)
      (by rcases n with n | n <;> cases z <;> first | exact n.elim | exact id)).trans
      ((on_lift far (fun _ _ _ => hid_node) _ n).trans (Kit.fill_congr (on_lift far (fun _ _ _ c => (c rfl).elim) _ n)))
  have off (z) (a : used z) (n : ∀ σ, ¬ (z.isTree σ ∨ z.isLabel σ)) (l : ¬ z.isLast) : g z = g' z :=
    ((off_last _ h a l).trans ((off_lift _ _ _ a n).trans (off_lift _ _ _ a n))).symm
  refine agree_on hb hS hβ hf len (fun z n => (at' z (.inl n)).trans (Kit.fill_congr (Kit.fill_none ?_)))
    (fun z n => (at' z (.inr n)).trans (Kit.fill_none ?_)) (off _ trivial (fun _ => not_or.2 ⟨id, id⟩) id) fun z n => ?_
  · cases z <;> first | rfl | exact n.elim
  · cases z <;> first | rfl | exact n.elim
  · cases z with
    | first a => cases a; exacts [off _ trivial (fun _ => not_or.2 ⟨id, id⟩) id, n.elim]
    | _ => first | exact n.elim | exact off _ trivial (fun _ => not_or.2 ⟨id, id⟩) id
theorem agree_planted {i} (hf : found X M x.2.1 = some (i, chal X M x.2.1)) (len : x.2.2.1.length = Whole.size (F := S.whole X M) (chal X M x.2.1))
    (T : Slate ℓ X M) : let g := (hashedModel far).pts T; let g' := (hashedModel far).pts (planted s x u far T)
    prover.ys s (coinsOf s x u g) g' = faker.ys s x g ∧ proved s (coinsOf s x u g) g' = some (shown (pageAt s x g i)) :=
  (agree_sown hb hS hβ far hf len (fill_plan _ _ _)).imp_right fun h => h fun _ =>
    ⟨(Model.pts_grind ..).trans (congrArg (fun o : Option (_ × _) => (o.getD _).1) (if_pos rfl)),
      (Model.pts_delta ..).trans (congrArg (fun o : Option (_ × _) => (o.getD _).2) (if_pos rfl))⟩
omit hS hβ in
/-- Off the hidden nodes and leaves the planted table holds the page's answers. -/
theorem planted_eq (i) (T : Slate ℓ X M) (b : Spot ℓ X M) : let g := (hashedModel far).pts T
    lift (hid s (faker.σ s x g) x u g) b = none → planted s x u far T b = (shadow (pageAt s x g i) s.1.2 T b).getD (T b) := by
  intro g h
  rw [planted, sown, Late.fill, Late.fill, h, shadow, ← seen_h hb]
  rcases b with ⟨_ | _ | ⟨z, _⟩, _⟩ <;> try rfl
  cases z with
  | grind h' j => show Option.getD (if _ then _ else _) _ = Option.getD (Option.or (if _ then _ else _) none) _; rw [Option.or_none]; rfl
  | label σ t k l =>
    rename_i p n
    let m := pageAt s x g i
    let b : Spot ℓ X M := ⟨.rest ⟨.label σ t k l, p⟩, n⟩
    show (lift (lack s m.σ x g) b).getD (T b) = (Option.or none ((m.guess b.1).map fun δ => (m.tell δ s.1.2 b.1).getD (T b))).getD (T b)
    by_cases a : σ = m.σ ∧ t = (S.whole X M).X.tag fun i j => (m.v.t i j).1
    · rw [show m.guess b.1 = some (l + m.v.lab k) from if_pos a, Option.none_or, Option.map_some, Option.getD_some]
      by_cases e : s.str ∘ .inr = l + m.v.lab k
      · rw [show m.tell (l + m.v.lab k) s.1.2 b.1 = some _ from if_pos e, show lift (lack s m.σ x g) b = some _ from if_pos ⟨a.1, a.2,
          (by rintro a b _ rfl; rw [add_comm a, ← add_assoc, add_self2, zero_add] : ∀ a b c : Vole.Bits (Wire S.c), c = a + b → a = b + c) _ _ _ e⟩]
        rfl
      · rw [show m.tell (l + m.v.lab k) s.1.2 b.1 = none from if_neg e, show lift (lack s m.σ x g) b = none from if_neg fun c => e
          ((by rintro a b _ rfl; rw [add_right_comm, add_self2, zero_add] : ∀ a b c : Vole.Bits (Wire S.c), c = b + a → a = c + b) _ _ _ c.2.2)]
    · rw [show m.guess b.1 = none from if_neg a, show lift (lack s m.σ x g) b = none from if_neg fun e => a ⟨e.1, e.2.1⟩]; rfl
  | _ => rfl
omit hb hS hβ in
theorem opening_len {c o} (h : o ∈ (opening (S := S) X M c).support) : o.length = Whole.size (F := S.whole X M) c := by
  obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact List.length_ofFn
variable [Fintype (Spot ℓ X M)]
/-- The simulator's draws with the hidden seeds give the prover's coins and table. -/
theorem law_planted (g₀ : Slate ℓ X M) (Φ : Coins S X M → Slate ℓ X M → ℝ≥0∞) : let ν := (kinds ℓ X M).laws Spot.law g₀
    (mean drawn fun x => mean (pi ν) fun T => mean (unif _) fun u =>
      Φ (coinsOf s x u ((hashedModel far).pts T)) (planted s x u far T) * ind (found X M x.2.1 ≠ none)) ≤
    mean (unif _) fun k => mean (pi ν) (Φ k) := by
  intro ν
  have law {b : Spot ℓ X M} (h : b.isTree ∨ b.isLabel ∨ b.isLast) : ν b = unif _ := if_pos (marked_iff.2 (by
    rcases b with ⟨_ | _ | ⟨z, _⟩, _⟩ <;> try exact h.elim False.elim (·.elim False.elim False.elim)
    cases z <;> first | exact Option.some_ne_none _ | exact h.elim False.elim (·.elim False.elim False.elim)))
  rw [drawn, mean_bind, mean_unif_prod]
  refine mean_mono _ fun r _ => ?_
  let Ψ (P : Plan S) (k) (T : Slate ℓ X M) := Φ (r, k) (fill (planAt (prover.h₃ s (r, k) ((hashedModel far).pts T)) P) T)
  have plan : (mean (unif _) fun k => mean (pi ν) (Φ (r, k))) = mean (unif _) fun P => mean (unif _) fun a =>
      mean (spares (Sh S X M)) fun k => mean (pi ν) (Ψ P (a, k)) := by
    rw [mean_unif_prod, mean_comm (unif (Plan S)), show spares (Sh S X M) = unif _ from unif_eq]
    refine congrArg _ (funext fun a => ?_)
    rw [mean_comm (unif (Plan S))]
    refine congrArg _ (funext fun k => ?_)
    rw [mean_comm (unif (Plan S))]
    exact law_plan (fun _ h => law (.inr (.inr h))) _ (fun T T' h => (same_last _ h).h₃ prover_own le_rfl) _
  rw [plan, mean_bind]
  refine mean_mono _ fun P _ => ?_
  simp only [mean_bind, mean_map]
  rcases e : found X M P with _ | ⟨i, c⟩
  · simp [e, ind]
  have hf : found X M P = some (i, chal X M P) := by rw [chal_eq e, e]
  have cut (F : Slate ℓ X M → ℝ≥0∞) : mean (pi ν) F = mean (pi ν) fun T => mean (pi fun b => if onTree b then ν b else .pure (T b)) F := by
    rw [← mean_patch ν onTree F]
    exact congrArg _ (funext fun T => by rw [← map_patch, mean_map])
  simp only [e, ind_pos (Option.some_ne_none _), mul_one]
  calc _ = mean (pi ν) fun T₀ => mean (opening X M (chal X M P)) fun o => mean (unif _) fun u =>
        mean (pi fun b => if onTree b then ν b else .pure (T₀ b)) fun T => mean (draws (Sh S X M)) fun d => mean (lefts (Sh S X M)) fun left =>
          Φ (coinsOf s (r, P, o, d, left) u ((hashedModel far).pts T)) (planted s (r, P, o, d, left) u far T) := by
        rw [mean_comm (pi ν)]
        refine congrArg _ (funext fun o => ?_)
        rw [mean_comm (pi ν)]
        simp only [← cut, mean_comm (lefts _) (pi ν), mean_comm (draws _) (pi ν), mean_comm (lefts _) (unif _), mean_comm (draws _) (unif _)]
        exact mean_comm ..
    _ = mean (pi ν) fun T₀ => mean (unif _) fun a => mean (spares (Sh S X M)) fun k =>
        mean (pi fun b => if onTree b then ν b else .pure (T₀ b)) (Ψ P (a, k)) := by
        refine congrArg _ (funext fun T₀ => Eq.trans ?_ (law_all (hashedModel far) s r P ((hashedModel far).pts T₀ (.salt s.1.1 r)) hS
          (fun b h => (if_pos h).trans (law (h.imp_right .inl))) (found_ok hf).2 (Ψ P)))
        refine mean_congr _ fun o ho => congrArg _ (funext fun u => mean_congr _ fun T hT => congrArg _ (funext fun d => congrArg _ (funext fun left => ?_)))
        have eσ : (hashedModel far).pts T₀ (.salt s.1.1 r) = faker.σ s (r, P, o, d, left) ((hashedModel far).pts T) :=
          Model.pts_via _ (Q := (¬ onTree ·)) (fun b n => by
            have := mem_pi hT b
            rw [if_neg n, PMF.mem_support_pure_iff] at this; exact this.symm) ⟨not_or.2 ⟨id, id⟩, fun _ => not_or.2 ⟨id, id⟩⟩
        rw [eσ]
        exact congrArg (fun h => Φ _ (fill (planAt h P) _)) (congrFun (agree_sown (x := (r, P, o, d, left)) hb hS hβ far hf (opening_len ho)
          fun _ _ => rfl).1 4).symm
    _ ≤ _ := by
        simp only [mean_comm (pi ν) (unif _), mean_comm (pi ν) (spares _), ← cut]; rfl
variable {G : Type} {RG : G → Type} (side : Table RG) {p : Asker RG Spot.Ans (Req S X M) Unit (Reply S X M) Prop} {j q d h n : ℕ}
/-- **The middle step,** on hashed trees. -/
theorem middle (hp : Late.Plays j q d h p) (hn : Law.Calls asks p n) :
    |won (play side False (pi Spot.law) (freshReal (hashedModel far)) p) - won (play side False (pi Spot.law) (freshSim (hashedModel far)) p)| ≤
      √(Core.work (j * q) d h * (1 / card S.Seed)) + n * (S.whole X M).faker.stuck := by
  let μ := hashedModel far
  let right (a : Req S X M × Draw S X M × Slate ℓ X M) := (simRun μ).wide 5 a.1 a.2.1 a.2.2
  let good (x : Draw S X M) := found X M x.2.1 ≠ none ∧ x.2.2.1.length = Whole.size (F := S.whole X M) (chal X M x.2.1)
  have fd {x} (h : good x) : ∃ i, found X M x.2.1 = some (i, chal X M x.2.1) := by
    obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 h.1
    exact ⟨y.1, by rw [chal_eq e, e]⟩
  have flag (a) : (right a).flag ↔ found X M a.2.1.2.1 = none := Option.map_eq_none_iff
  have := veiled side (pi Spot.law) (unif (S.whole X M).Rest)
    (fun g s => drawn.bind fun x => (pi ((kinds ℓ X M).laws Spot.law g)).map (s, x, ·)) right
    (fun a u => if good a.2.1 then (realRun μ).wide 5 a.1 (coinsOf a.1 a.2.1 u (μ.pts a.2.2)) (planted a.1 a.2.1 u far a.2.2) else right a)
    (freshReal μ) (η := (S.whole X M).faker.stuck) (ε := 1 / card S.Seed) ENNReal.toReal_nonneg (by positivity) (fun a u => ?_)
    (fun a u b e => ?_) (fun a b _ => ?_) (fun g s ψ => ?_) (fun g s => ?_) hp hn
  · convert this using 5
    funext g s
    simp only [freshSim, Kinds.Run.new, PMF.map_bind, PMF.map_comp]; rfl
  · split
    · next c =>
      obtain ⟨i, e⟩ := fd c
      exact (agree_planted hb hS hβ far e c.2 _).2.trans (by simp only [right, Kinds.Run.wide, simRun, page, e]; rfl)
    · rfl
  · split
    · next c =>
      obtain ⟨i, f⟩ := fd c
      refine if_neg fun m => ?_
      replace m := (congrArg ((kinds ℓ X M).Under 5 · b) (agree_planted (u := u) hb hS hβ far f c.2 a.2.2).1).mp m
      exact Option.some_ne_none _ ((if_pos m).symm.trans (Option.or_eq_none_iff.1 e).2)
    · exact e
  · by_cases c : good a.2.1
    swap
    · simp [c, ind]
    obtain ⟨i, f⟩ := fd c
    simp only [if_pos c]
    have key (u) (e : lift (hid a.1 (faker.σ a.1 a.2.1 (μ.pts a.2.2)) a.2.1 u (μ.pts a.2.2)) b = none) :
        ((realRun μ).wide 5 a.1 (coinsOf a.1 a.2.1 u (μ.pts a.2.2)) (planted a.1 a.2.1 u far a.2.2)).writes b = (right a).writes b := by
      simp only [right, Kinds.Run.wide, Late.cover, realRun, simRun, page, f, Option.map_some, Option.elim_some, Option.none_or]
      rw [(agree_planted hb hS hβ far f c.2 _).1, planted_eq hb far i _ b e]
      split
      · cases shadow (pageAt a.1 a.2.1 (μ.pts a.2.2) i) a.1.1.2 a.2.2 b <;> rfl
      · next m => rw [Option.or_none]; exact (by_contra fun k => m (shadow_under hb μ k) : _ = none).symm
    exact le_trans (mean_ind_mono _ fun u _ ne => (mt (key u) ne :)) (rare_hid ..)
  · refine le_trans (le_of_eq ?_) ((law_planted (s := s) hb hS hβ far g fun k T => ψ ((realRun μ).wide 5 s k T)).trans_eq
      (by simp only [freshReal, Kinds.Run.new, mean_bind, mean_map]; rfl))
    simp only [mean_bind, mean_map, flag]
    refine mean_congr _ fun x hx => congrArg _ (funext fun T => congrArg _ (funext fun u => ?_))
    by_cases c : found X M x.2.1 = none
    · simp [c, ind]
    · refine congrArg (ψ · * _) (if_pos ⟨c, ?_⟩)
      obtain ⟨r, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
      obtain ⟨P, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
      obtain ⟨o, ho, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
      obtain ⟨_, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
      exact opening_len ho
  · simp only [mean_bind, mean_map, flag, drawn, mean_const]
    rw [Faker.stuck, ← mean_ind, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
    exact le_rfl
end Vrf.Ring.Hide
