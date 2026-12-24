import VrfRefine.RotatableRaw.Main
import VrfRefine.RotatableHash.Main
/-! # The premises are met, and the claims have content -/
noncomputable section
namespace VrfRefine.RotatableRaw
open Classical rotatable_vrf Vrf.Transparency.Bytes Common Rotatable Rotatable.Play RotatableHash MeasureTheory

/-- The first L bytes of SHAKE128 and SHAKE256. -/
def prefixes (L : ℕ) : Oracle L := fun s i => s.elim Fips204.Keccak.shake128 Fips204.Keccak.shake256 i
/-- Some outside calls meet the premise at every G, and at the first bytes of SHAKE they are the crate's own. -/
def Met : Prop := ∀ cap L, 384 ≤ cap → cap ≤ 8 * L → table cap (prefixes L) = shake cap ∧
  ∃ X : Oracle L → Ext, (∀ G, Computes (X G) (table cap G)) ∧ X (prefixes L) = RotatableHash.crate
theorem premises_met : Met := fun cap L hc hL => by
  have e : table cap (prefixes L) = shake cap := funext fun z => congrArg (fun l => Fin.ofNat _ (number l))
    (List.ext_getElem (by simp; omega) fun i _ _ => by simp [prefixes, stream])
  choose F hF using served cap
  refine ⟨e, fun G => if G = prefixes L then RotatableHash.crate else F (table cap G), fun G => ?_, if_pos rfl⟩
  dsimp only; split
  · next u => rw [u, e]; exact joins cap hc
  · exact hF _

/-- Every table comes from some G. A call at the text of a point calls that point. -/
def Onto : Prop := ∀ cap L, cap ≤ 8 * L → (∀ g, ∃ G : Oracle L, table cap G = g) ∧
  ∀ (G : Oracle L) (z : Pt), seen cap G (call z.text) = (fun _ => G z.text) <$> call z
theorem onto : Onto := fun cap L hL => by
  refine ⟨fun g => ?_, fun G z => ?_⟩
  · have all (y) : ∃ v : Block L, cut cap v = y := by
      have : y ∈ ((unif (Block L)).map (cut cap)).support := by rw [cut_law hL]; simp [unif]
      exact ((PMF.mem_support_map_iff ..).1 this).imp fun _ => (·.2)
    choose r hr using all
    exact ⟨Function.extend Pt.text (fun z => r (g z)) 0, funext fun z => by rw [table, separates.extend_apply, hr]⟩
  · have h : ∃ y : Pt, y.text = z.text := ⟨z, rfl⟩
    rw [seen, via_call, dif_pos h, separates h.choose_spec]

/-- A sure event is not below 1, the oracle of zeros stalls, and 2^64 calls with 2^20 proofs of 2^16 names give an error below 2^-62. -/
def Content : Prop := (∀ L ε, Below (L := L) (fun _ => 1) ε → 1 ≤ ε) ∧ (∀ cap L, Stalls (table cap (0 : Oracle L))) ∧
  err (2 ^ 16) (2 ^ 64) (2 ^ 20) ≤ 1 / 2 ^ 62
theorem mean_one {L p} (m : Raw.Mean (B := fun _ : Bytes ⊕ Bytes => Block L) (fun _ => unif _) (fun _ => 1) p) : p = 1 := by
  let : MeasurableSpace (Block L) := ⊤
  rw [← m.2, integral_const, probReal_univ, one_smul]
theorem content : Content := by
  refine ⟨fun L ε ⟨p, le, m⟩ => mean_one m ▸ le, fun cap L => ⟨0, by positivity, fun i _ => ?_⟩, by norm_num [err, spent, most]⟩
  have : number (.ofFn (0 : Block L)) = 0 := Rotatable.eq_of_bit fun i => by
    rw [bit_number, bit_zero, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; split <;> exact bit_zero _
  simp [Rotatable.out, table, cut_eq, this, field]

/-- An attacker that calls G and lists a proof keeps the limits. -/
theorem limits_met (L s) (c : Block L → Octets) : Within 0 ((fun v => [(false, .key (c v), c v)]) <$> (call s : Caller L _)) 1 1 :=
  ⟨by norm_num, Law.calls_map.2 (Hop.calls_one _), fun _ => ⟨le_rfl, fun _ m => List.mem_singleton.1 m ▸ .inl le_rfl⟩⟩

/-- A verifier that accepts every proof, with a label that the proof picks. -/
@[reducible] def loose (cap : ℕ) : Vrf.Core.Verifier Pt (Ans cap) :=
  ⟨Octets, Octets, Vrf.Math.F320, Among, fun _ _ π => pure (some (if π.1 = [] then 0 else 1))⟩
/-- Control: it breaks the bound on forks. -/
def Loses : Prop := ∀ cap L long, cap ≤ 8 * L → ¬ ∀ A : Caller L ((Octets × Octets × Among) × Among),
  Bound cap long (fun G => (loose cap).forks (.fixed (table cap G)) fun _ => seen cap G A)
    ((fun a => offer long a.1.1 a.1.2.1 a.1.2.2 ++ offer long a.1.1 a.1.2.1 a.2) <$> A) 0
theorem none_claimed {cap} : ∀ l : List Rotatable.Item, (∀ c ∈ l, Leaves (· = none) (claim (cap := cap) c)) →
    Leaves (·.reduceOption = []) (l.mapM (claim (cap := cap)))
  | [], _ => rfl
  | c :: l, h => by
    rw [List.mapM_cons]
    exact Hop.leaves_bind (h c (.head _)) fun _ e => Hop.leaves_bind (none_claimed l fun c m => h c (.tail _ m)) fun _ u => e ▸ u
theorem loose_loses : Loses := fun cap L long hL all => by
  let e : Octets := .new _
  let l := offer long e e ([], [], e) ++ offer long e e ([e], [], e)
  have shape : l.length ≤ 2 ∧ ∀ c ∈ l, c.2.1.names ≤ 2 ∧ Leaves (· = none) (claim (cap := cap) c) := by
    have one (a : List Octets) (k : a.length ≤ 1) : (offer long e e (a, [], e)).length ≤ 1 ∧
        ∀ c ∈ offer long e e (a, [], e), c.2.1.names ≤ 2 ∧ Leaves (· = none) (claim (cap := cap) c) := by
      unfold offer; split
      · refine ⟨le_rfl, fun c m => List.mem_singleton.1 m ▸ ⟨by simpa [Task.names] using k, ?_⟩⟩
        rw [claim]; split; · rfl
        exact Hop.leaves_bind (P := (· = none)) (by unfold readPub; rw [if_neg (by decide)]; rfl) fun _ u =>
          Hop.leaves_bind (Hop.leaves_true _) fun _ _ => u ▸ rfl
      · simp
    exact ⟨(List.length_append ..).trans_le (add_le_add (one _ (by simp)).1 (one _ (by simp)).1),
      fun c m => (List.mem_append.1 m).elim ((one _ (by simp)).2 c) ((one _ (by simp)).2 c)⟩
  have W : Within 2 (pure l : Caller L _) 0 2 := ⟨by norm_num, trivial, shape.1, fun c m => .inl (shape.2 c m).1⟩
  obtain ⟨b, -⟩ := all (pure ((e, e, [], [], e), [e], [], e)) builds 2 0 2 W
  have zero : binds long (binder builds 2 long (turned cap (pure l : Caller L _))) = 0 := by
    refine Vrf.Nizk.pr_zero _ (Hop.leaves_bind (P := (· = [])) ?_ fun _ u => u ▸ id)
    rw [binder, mine_eq, Functor.map_map]
    refine Vrf.Nizk.leaves_map_iff.2 (Vrf.Nizk.leaves_mono (dug_counts (m := 0) (l := (·.2)) (counts cap builds 2 0 0).2 (W.turned hL).counts.1
      (Hop.leaves_bind (turned_leaves (P := (· = l)) rfl) fun _ u => Hop.leaves_bind (none_claimed _ fun c m => (shape.2 c (u ▸ m)).2)
        fun _ v => (congrArg List.length v).le)).2.2 fun r k => ?_)
    simp [pack, List.length_eq_zero_iff.1 (Nat.le_zero.1 k.1)]
  have sure (G : Oracle L) : (loose cap).forks (.fixed (table cap G)) (fun _ => seen cap G (pure ((e, e, [], [], e), [e], [], e))) = 1 := by
    rw [Vrf.Core.Verifier.forks, Env.Pr, Env.law_fixed]
    show ((PMF.pure _ : PMF Prop) True).toReal = 1
    simp
  rw [funext sure] at b
  have : 1 ≤ err 2 0 2 + binds long (binder builds 2 long (turned cap (pure l : Caller L _))) + 0 := content.1 L _ b
  rw [zero] at this
  norm_num [err, spent, most] at this

/-- Control: with too few bytes the table is not uniform. -/
theorem short_fails : ¬ Raw.Mean (fun _ => unif _) (fun G : Oracle 0 => (Env.fixed (table 1 G)).Pr ((· = 0) <$> call (.seed 0)))
    ((Env.random (law 1)).Pr ((· = 0) <$> call (.seed 0))) := fun m => by
  have e (G : Oracle 0) : (Env.fixed (table 1 G)).Pr ((· = 0) <$> call (.seed 0)) = 1 := by
    rw [Env.Pr, Env.law_fixed]
    show ((PMF.pure (table 1 G (.seed 0) = 0) : PMF Prop) True).toReal = 1
    simp [table, cut, number]
  rw [funext e] at m
  have := mean_one m
  rw [Env.Pr, Env.law_random] at this
  change (((unif (Fin 2)).bind fun v => .pure (v = 0) : PMF Prop) True).toReal = 1 at this
  simp [unif, tsum_fintype] at this
/-- For all outside calls, the server replies with the crate's proof at uniform coins, and G answers the client's own calls. -/
theorem serving_pin {L} (X : Ext) (D o) (n : ¬ o.2.large D) (f : Option Bytes → Prop) (r : (Fin (2 ^ 15) → Fin 256) → Option Bytes)
    (e : ∀ s, proof o (Rust.unbytes (.ofFn s)) = .ok (r s)) (s) (k : Block L → Prop) :
    serving D X (f <$> call (R := Two (fun _ => Block L) fun _ => Option Bytes) (.inr o)) =
      (fun s => f (r s)) <$> sample (unif (Fin (2 ^ 15) → Fin 256)) ∧
    serving D X (k <$> call (R := Two (fun _ => Block L) fun _ => Option Bytes) (.inl s)) = k <$> call s := by
  refine ⟨?_, rfl⟩
  rw [serving, via_map, via_call]
  simp only [if_neg n, e, got_ok, Functor.map_map]
end VrfRefine.RotatableRaw
