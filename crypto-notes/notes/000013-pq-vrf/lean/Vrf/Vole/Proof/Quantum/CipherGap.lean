import Vrf.Vole.Proof.Quantum.CipherStep
/-! # The bound for step 2, and the crowd terms -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Function Plant Qrom Late Nizk Fintype
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd instBEqProd
attribute [local implicit_reducible] hashed hashedFaker
abbrev proves {G Z St : Type} : Ask G Z St Unit → Bool := fun c => match c with | .prove .. => true | _ => false
theorem mark_rare {G Z St P A α : Type} {RG : G → Type} {V : Z → Type} {side : Table RG} {once rep} {look : Notes St A → Table V}
    {sv : St → Notes St A → PMF A} (f : A → Prop) {η} (h : ∀ s l, mean (sv s l) (fun y => ind (f y)) ≤ η) {p : Asker RG V St Unit P α} {n}
    (hp : Law.Calls proves p n) : mean (lawWith (counter side once rep look sv) p []) (fun r => ind (∃ y ∈ r.2, f y.2)) ≤ n * η := by
  simpa using mean_lawWith_le_calls (Ψ := fun l : Notes St A => ind (∃ y ∈ l, f y.2)) (Inv := fun _ _ => True) (fun _ _ _ _ _ _ _ => trivial)
    (fun x l _ _ _ => by
      cases x with
      | prove s u =>
        simp only [counter]
        cases List.find? (fun y => decide (once ∧ y.1 = s)) l with
        | some y => exact (mean_pure ..).trans_le le_self_add
        | none =>
          simp only [Option.elim_none, mean_map, List.mem_cons, exists_eq_or_imp, Bool.toNat_true, Nat.cast_one, one_mul]
          exact (mean_ind_or_le ..).trans (by rw [mean_const, add_comm]; exact add_le_add le_rfl (h s l))
      | _ => exact (mean_pure ..).trans_le le_self_add) hp hp (s := []) trivial
namespace CipherTree.Fix
variable {F : CipherTree} [F.Way] {P : Type} {x : Fix F P} [Fintype F.P] [Fintype F.Pts] {G α : Type} {RG : G → Type} (side : Table RG) {p : F.Pl RG P α} {n : ℕ}
  (hn : Law.Calls proves p n)
include hn
omit [Fintype F.Pts] in
theorem off_le (E) : (mean (pi (F.cells x.μ)) fun c => mean (lawWith (counter side True (·.1.reply) (x.look E) fun s l => fixed c (x.sv E s l)) p [])
    fun r => ind (x.Off E c r.2)) ≤ n * .ofReal (F.clash x.μ) := by
  rw [eager_clerk (F.cells x.μ) p fun r c => ind (x.Off E c r.2)]
  simpa [Off] using mean_lawWith_le_calls (h := late side E) (Ψ := fun u => mean (pi (F.cells x.μ)) fun c => ind (x.Off E (Late.fill u.2 c) u.1))
    (Inv := fun _ u => x.Inv u.1 u.2) (fun y u _ _ i r hr => by
      obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact clerk_keeps _ (fun s l T _ => inv_keeps E s l T) y _ _ i a ha) (fun y u _ _ i => by
      refine (mean_map ..).trans_le ?_
      cases y with
      | prove s _ =>
        simp only [clerk]
        generalize List.find? _ u.1 = o
        cases o with
        | some y => exact (mean_pure ..).trans_le le_self_add
        | none => simpa only [Option.elim_none, mean_lawWith_map, Bool.toNat_true, Nat.cast_one, one_mul] using off_step E s u.1 u.2 i
      | _ => exact (mean_pure ..).trans_le le_self_add) hn hn (s := ([], fun _ => none)) inv_start
omit [Fintype F.Pts] in
theorem bad_le (E) : mean (lawWith (counter side True (·.1.reply) (x.look E) (x.fresh E)) p []) (fun r => ind (x.Bad r.2)) ≤
    n * .ofReal F.kit.F.stuck + (mean (lawWith (counter side True (·.1.reply) (x.look E) (x.fresh E)) p []) (fun r => ind (x.Crowd r.2)) +
      (F.h * n).choose (x.μ + 1) * (card F.Seed : ℝ≥0∞)⁻¹ ^ x.μ) := by
  refine (mean_ind_or_le ..).trans (add_le_add (mark_rare (fun y : x.Nt => y.1.flag) (fun s l => ?_) hn)
    ((mean_ind_or_le ..).trans (add_le_add le_rfl (many_rare (fun y : x.Nt => y.2.elim [] fun a => vals a.2.2) F.h x.μ
      (fun s l y c m k => ?_) (fun _ _ => rfl) hn)))) <;> rw [fresh, mean_bind] <;> refine mean_le _ fun a _ => ?_ <;> rcases a with _ | a
  · simp [none']
  · rw [← show _ = ENNReal.ofReal F.kit.F.stuck from F.kit.stuck_eq]
    have := conv_law (F := F) fun a _ => ind (a.2 = none)
    simp only [mean_const] at this
    simp only [Option.elim_some, mean_bind, mean_map, both, mean_const, this, le_refl]
  · simpa using sets_mono _ _ _ le_self_add
  · simp only [Option.elim_some, mean_bind, mean_map, mean_const]
    rw [mean_unif_prod]
    exact mean_le _ fun P _ => (sets_places (outs_ok P).1 y c m k).trans (sets_mono _ _ _ (Nat.add_le_add_left (outs_ok P).2 _))
omit hn
variable (ag : x.k.Agree) {p : F.Pl RG P Prop} {j q d h : ℕ} (hp : Vole.Plays j q d h n p)
variable (x) in
/-- The desk that the player sees, with the kernel f. -/
def seen (p : F.Pl RG P Prop) (f : F.Cip → F.R.St → PMF (F.Out' P)) (E : F.Cip) := lawWith (counter side True (·.reply)
  (fun l => F.look x.D E (view l x.g)) fun s _ => f E s) p []
variable (x) in
def crowd (p : F.Pl RG P Prop) : ℝ≥0∞ := mean (unif F.Cip) fun E =>
  mean (lawWith (counter side True (·.1.reply) (x.look E) (x.fresh E)) p []) fun r => ind (x.Crowd r.2)
include ag hp in
theorem step_le (out : Prop → Prop) : (mean (unif F.Cip) fun E => mean (x.seen side p x.sims E) fun r => ind (out r.1)) ≤
    (mean (unif F.Cip) fun E => mean (x.seen side p x.mids E) fun r => ind (out r.1)) + (.ofReal √(Core.work (j * q) d h * F.load x.μ) +
      n * (.ofReal (F.clash x.μ) + .ofReal F.kit.F.stuck) + (F.h * n).choose (x.μ + 1) * (card F.Seed : ℝ≥0∞)⁻¹ ^ x.μ) + x.crowd side p := by
  have hn := (plays hp).2
  simp only [seen, ← real_mid side p _ fun a => ind (out a), ← planted_law side p fun a => ind (out a), crowd]
  rw [← mean_add_const, ← mean_add]
  refine mean_mono _ fun E _ => ?_
  have fr (φ : Prop × Notes F.R.St x.Nt → ℝ≥0∞) : mean (lawWith (counter side True (·.1.reply) (x.look E) (x.fresh E)) p []) φ =
      mean (pi (F.cells x.μ)) fun c => mean (lawWith (counter side True (·.1.reply) (x.look E) fun s l => fixed c (x.sv E s l)) p []) φ := by
    rw [eager_clerk (F.cells x.μ) p fun r _ => φ r, ← late_fresh]; simp only [mean_const]
  have a := clerk_late' (side := side) (once := True) (rep := fun y : x.Nt => y.1.reply) (look := x.look E) (F.cells x.μ)
    (fun l c => x.look (planted c E) l) (bad := x.Bad) (ε := F.load x.μ) (by unfold load; positivity) inv_start
    (fun s l T _ => inv_keeps E s l T) bad_stays (rare E) p (plays hp).1 fun c y l => out y ∧ ¬ x.Off E c l
  have b (c) := counter_below (side := side) (once := True) (rep := fun y : x.Nt => y.1.reply) (look := x.look (planted c E))
    (rep' := fun y : Nt' F P => y.1.reply) (look' := x.look (planted c E)) x.drop (sv := fun s l => fixed c (x.sv E s l))
    (sv' := x.real (planted c E) (plans c) (seeds c)) (bad := fun l => x.Bad l ∨ x.Off E c l) (fun _ => rfl)
    (fun l => by simp only [look, Late.read, List.map_map]; rfl) (fun y l => .imp (bad_stays y l) .inl) (fun s l _ => agree_le ag E c s l) p out
  have e := bad_le (x := x) side hn E
  rw [← fresh_sim side p E fun r => ind (out r.1), fr]
  rw [fr] at e
  refine le_trans ?_ ((add_le_add (a.trans (add_le_add (mean_mono _ fun c _ => le_trans (mean_ind_mono _ fun r _ h =>
    ⟨h.1.1, not_or.2 ⟨h.2, h.1.2⟩⟩) (b c)) le_rfl)) (add_le_add (off_le side hn E) e)).trans_eq (by ring))
  rw [← mean_add, ← mean_add]
  refine mean_mono _ fun c _ => ?_
  rw [← mean_add, ← mean_add]
  exact mean_mono _ fun r _ => (ind_mono (p' := ((out r.1 ∧ ¬ x.Off E c r.2) ∧ ¬ x.Bad r.2) ∨ x.Off E c r.2 ∨ x.Bad r.2)
    fun o : out r.1 => (Classical.em _).elim (.inr ∘ .inl) fun a => (Classical.em _).elim (.inr ∘ .inr) fun b => .inl ⟨⟨o, a⟩, b⟩).trans ((ind_or_le ..).trans (add_le_add le_rfl (ind_or_le ..)))
omit [Fintype F.Pts] [Fintype F.P] in
theorem cnt_eq (l : Notes F.R.St x.Nt) (d) :
    x.cnt (read x.drop l) d = (l.flatMap fun y => y.2.2.elim [] fun a => [F.sh x.D a.1]).count d := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨s, o, _ | a⟩ := y <;> simp only [cnt, Late.read, List.map_cons, List.countP_cons, List.flatMap_cons, List.count_append] at ih ⊢ <;>
      rw [ih] <;> simp [drop, List.count_cons, add_comm]
omit [Fintype F.Pts] in
/-- A short salt that is drawn. -/
theorem crowd_drawn {P : Type} {μ D g} {κ : Kers F P} {p : F.Pl RG P Prop} (hn : Law.Calls proves p n)
    (hk : ∀ s, κ.pick s = .pure none ∨ ∃ f : F.z.Sent → κ.N, κ.pick s = (unif F.z.Sent).map fun r => some (F.name (s, r), f r)) {ι} (hs : F.sent = some ι) (E) :
    let x : Fix F _ := ⟨μ, D, g, κ⟩
    mean (lawWith (counter side True (·.1.reply) (x.look E) (x.fresh E)) p []) (fun r => ind (x.Crowd r.2)) ≤
      n.choose (x.μ + 1) * (card (F.A × F.B) : ℝ≥0∞)⁻¹ ^ x.μ := by
  intro x
  refine le_trans (mean_ind_mono _ fun r _ ⟨d, h⟩ => ⟨d, h.trans_eq (cnt_eq r.2 d)⟩) ((many_rare
    (fun y : x.Nt => y.2.elim [] fun a => [F.sh x.D a.1]) 1 x.μ (fun s l y c m k => ?_) (fun _ _ => rfl) hn).trans_eq (by rw [one_mul]))
  · have sh (r) : F.sh x.D (F.name (s, r)) = ι r := by
      have e : ∃ y, F.name y = F.name (s, r) := ⟨_, rfl⟩
      rw [CipherTree.sh, hs, Option.elim_some, dif_pos e, F.name.injective e.choose_spec]
    rw [fresh, mean_bind, show x.k.pick s = κ.pick s from rfl]
    obtain e | ⟨f, e⟩ := hk s <;> rw [e]
    · simpa using sets_mono _ _ _ le_self_add
    · simp only [Option.elim_some, mean_bind, mean_map, mean_const, sh]
      have := sets_places (I := Unit) (l := [()]) (by simp) y c m k
      rw [mean_unif_any _ inferInstance, ← mean_unif_congr ((ι.trans (Equiv.funUnique Unit _).symm))] at this
      exact this
omit [Fintype F.Pts] in
theorem crowd_sent {μ D g hS wit} {p : F.Pl RG _ Prop} (hn : Law.Calls proves p n) (hc : F.co = .fresh) {ι} (hs : F.sent = some ι) (E) :
    let x : Fix F _ := ⟨μ, D, g, F.kers hS wit g⟩
    mean (lawWith (counter side True (·.1.reply) (x.look E) (x.fresh E)) p []) (fun r => ind (x.Crowd r.2)) ≤
      n.choose (x.μ + 1) * (card (F.A × F.B) : ℝ≥0∞)⁻¹ ^ x.μ :=
  crowd_drawn side hn (fun s => by
    rw [show (F.kers hS wit g).pick s = F.kit.pick wit g s from rfl, Kit.pick]
    cases wit s with
    | none => exact .inl rfl
    | some w => exact .inr ⟨fun r => (r, w), by simp only [Option.elim_some, Kit.nonce, hc, salt_eq]⟩) hs E
end CipherTree.Fix
end Vrf.Vole
