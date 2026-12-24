import Vrf.Transparency.Proof.TightMany
import Vrf.Transparency.Proof.Planter
/-! # The bound by loads: one generation with planted labels

The reduction plants all values that were hashed before the start. Those of inputs are uniform, and so they are free points for
each `α` and `β`. Only the values that the distinguisher names are marked. -/
noncomputable section
namespace Vrf.Transparency.Ideal
open Classical Common Vrf.Core Vrf.Early Fintype Alternating Vrf.Transparency.Random
open scoped ENNReal
attribute [-instance] instDecidableEqSum

theorem Batch.keeps {B Q C T α σ : Type} {A : Q → Type} {ι R : C → Type} [AddCommGroup B] [Fintype B] [∀ c, Fintype (ι c)]
    [∀ c, DecidableEq (ι c)] (b : Batch B C T ι R) (h : Host A σ) (P : Equiv.Perm B) (ψ : List (List (B × B)) → ℝ≥0∞)
    {o : (Bool × B) ⊕ Q ⊕ C → Bool} (ho : ∀ c, o (.inr (.inr c)) = true) (D : Prog _ (Two (fun _ : Bool × B => B) (Two A R)) α) :
    ∀ t, Law.Calls o D 0 → mean (lawWith (b.ideal h P) D t) (fun u => ψ u.2.1.2) ≤ ψ t.1.2 := by
  induction D with
  | ret a => intro t _; simp [lawWith]
  | draw l k ih => intro t c; simp only [lawWith, mean_bind]; exact mean_le _ fun x hx => ih x t (c x hx)
  | ask x k ih =>
    intro t c
    have c' := fun r => Nat.zero_sub _ ▸ c.2 r
    rcases x with z | x | x <;> simp only [lawWith, mean_bind]
    · simp only [Batch.ideal, mean_pure]; exact ih _ _ (c' _)
    · simp only [Batch.ideal, mean_map]; exact mean_le _ fun r _ => ih _ _ (c' _)
    · have := c.1; simp [ho] at this

variable {X Z S F : Type} {V : Z → Type} [Field F] [Fintype F] [Fintype S] [Nonempty S] (ν : (z : Z) → PMF (V z)) (j m : ℕ)
abbrev hashing : (Bool × F) ⊕ Tell (Sown X Z S F) (X ⊕ F) → Bool :=
  fun | .inr (.pass (.inl (.inr _))) | .inr (.label _) => true | _ => false
abbrev naming : (Bool × F) ⊕ Tell (Sown X Z S F) (X ⊕ F) → Bool := (· matches .inr (.pass (.inl (.inr (.inr _)))))
theorem host_batches (c : (Bool × F) ⊕ Tell (Sown X Z S F) (X ⊕ F)) (t) (n : ℕ) :
    Law.Spends (· matches .inr (.inr _)) (passing (plantHost (V := V) j m) c t) (n + t.isLeft.toNat + (false).toNat)
      fun r k => n + r.2.isLeft.toNat ≤ k := by
  rcases c with z | c
  · simp [passing, Law.Spends, call, Prog.map_eq, Prog.bind]
  · refine spends_right ?_
    convert (host_spends j m c t n).1 using 1
    · funext c; cases c <;> rfl
    · rfl
/-- A potential on the list of hashes bounds the mean of `ψ` on the pairs that the reduction gets. -/
theorem sown_le {α : Type} {d : ℕ} (P : Equiv.Perm F) (ψ : List (List (F × F)) → ℝ≥0∞) (zero : ψ [] = 0) (Φ : List ((X ⊕ F) × F) → ℕ → ℝ≥0∞)
    (new : ∀ T x r, mean (unif F) (fun v => Φ ((.inl x, v) :: T) r) ≤ Φ T (r + 1))
    (old : ∀ T x v r, (x, v) ∈ T ∨ x.isRight → Φ ((x, v) :: T) r ≤ Φ T (r + 1))
    (start : ∀ T r, T.length ≤ m → T.countP (·.1.isRight) ≤ d → mean ((sowing F m (m + 1)).draws (plantOf j m T))
      (fun ω => ψ [(sowing F m (m + 1)).rows _ ω.1 ω.2]) ≤ Φ T r)
    (D : Prog _ (Two (fun _ : Bool × F => F) (Tell.Reply (Hashes (KeyHash S F) (X ⊕ F) F V) F (Pub S F))) α) :
    ∀ L l T K W r e, Law.Calls hashing D r → Law.Calls naming D e → T.length + r ≤ m → T.countP (·.1.isRight) + e ≤ d →
    mean (lawWith ((sowing F m (m + 1)).ideal (hashes keyLaw (own X F) ν) P) (D.serve (passing (plantHost j m)) (.inl (l, T)))
      ((L, []), (K, column T), W)) (fun u => ψ u.2.1.2) ≤ Φ T r := by
  induction D with
  | ret a => intros; simp [Prog.serve, lawWith, zero]
  | draw p f ih =>
    intro L l T K W r e cr ce h₁ h₂
    simp only [Prog.draw_eq, serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
    exact mean_le _ fun b hb => ih b L l T K W r e (cr b hb) (ce b hb) h₁ h₂
  | ask c f ih =>
    intro L l T K W r e cr ce h₁ h₂
    by_cases hc : ∃ c', c = .inr c' ∧ ∀ x, c' ≠ .pass x
    · obtain ⟨c, rfl, hc⟩ := hc
      have : (Prog.ask (.inr c) f).serve (passing (plantHost j m)) (.inl (l, T)) = sample (unif S) >>= fun s =>
          call (Sum.inr (Sum.inr (plantOf j m T))) >>= fun w =>
            (Prog.ask (.inr c) f).serve (passing (plantHost j m)) (.inr (begun j m l T s w)) := by
        cases c
        · exact absurd rfl (hc _)
        all_goals simp only [Prog.ask_eq, serve_seq, serve_call, passing, plantHost, begin_eq, right, via_bind, via_sample, via_call,
          bind_assoc, pure_bind]
      rw [this, mean_lawWith_sample_seq]
      refine mean_le _ fun s _ => ?_
      rw [mean_lawWith_call_seq, Batch.mean_ideal]
      exact (mean_mono _ fun ω _ => Batch.keeps _ _ P ψ (fun _ => rfl) _ _
        (calls_serve (fun t => (Sum.isLeft t).toNat) (host_batches j m) _ (calls_none _))).trans (start T r (by omega) (by omega))
    rcases c with z | (((c | x) | z) | _ | x)
    rotate_right 2
    · exact absurd ⟨_, rfl, nofun⟩ hc
    · exact absurd ⟨_, rfl, nofun⟩ hc
    all_goals simp only [Prog.ask_eq, serve_seq, serve_call, passing, plantHost, right, via_map, via_call, bind_map_left,
      mean_lawWith_call_seq, Batch.ideal, hashes, mean_map, mean_pure, seen, seeds]
    · exact ih _ _ l T K W r e (cr.2 _) (ce.2 _) h₁ h₂
    · exact mean_le _ fun a _ => ih _ L _ T _ W r e (cr.2 _) (ce.2 _) h₁ h₂
    swap; · exact mean_le _ fun a _ => ih _ L _ T K _ r e (cr.2 _) (ce.2 _) h₁ h₂
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r from cr.1)
    have next v := ih v L l ((x, v) :: T) K W r _ (cr.2 _) (ce.2 _) (by simp; omega) (by
      have := ce.1; rw [List.countP_cons]; cases x <;> simp at this ⊢ <;> omega)
    rcases h : column T x with _ | v
    · simp only [ro_none _ h, mean_map, ← column_cons]
      refine (mean_mono _ fun v _ => next v).trans ?_
      cases x
      exacts [new .., mean_le _ fun v _ => old _ _ _ _ (.inr rfl)]
    · simp only [ro_some _ h, mean_pure]
      have := next v
      rw [column_cons, Function.update_eq_self_iff.2 h.symm] at this
      exact this.trans (old _ _ _ _ (.inl (mem_of_column h)))

/-- The hashes of inputs, and their points under `α` and `β`. -/
def hashed (T : List ((X ⊕ F) × F)) : Finset F := ((T.filter (·.1.isLeft)).map (·.2)).toFinset
def moved (a : Fˣ × F) (T : List ((X ⊕ F) × F)) : List F := (hashed T).toList.map fun u => a.1 * u + a.2
variable {π : F × F → F} (hπ : Batch.IsSide π) (H : AddSubgroup F) {L : ℕ} (hL : 1 ≤ L)
omit [Fintype F] in
theorem load_sub {l l' : List F} (g : F → F) (n : l.Nodup) (h : l ⊆ l') (x : F) : load H x (l.map g) ≤ load H x (l'.map g) := by
  simp only [load, List.countP_map]; exact (n.subperm h).countP_le _
theorem moved_new (T : List ((X ⊕ F) × F)) (x n) (a : Fˣ × F) :
    mean (unif F) (fun v => crowded H L (moved a ((.inl x, v) :: T)) n) ≤ crowded H L (moved a T) (n + 1) := by
  refine (mean_mono _ fun v _ => crowded_mono H L (f' := (v :: (hashed T).toList).map fun u => a.1 * u + a.2)
    (load_sub H _ (Finset.nodup_toList _) fun u => by simp [hashed]; grind) le_rfl).trans
    (crowded_step H _ (fs := [fun u => a.1 * u + a.2]) (fun y k n j => ?_) L _ n)
  simp only [List.map_cons, List.map_nil, load_cons, load_nil, zero_add]
  exact tuples_step _ _ ((mean_unif_equiv ((Units.mulLeft a.1).trans (.addRight a.2)) fun v => ind (y - v ∈ H)).trans
    (mean_class_eq H y)).le ..
omit [Fintype F] in
theorem moved_old (T : List ((X ⊕ F) × F)) (x v) (h : (x, v) ∈ T ∨ x.isRight) (a : Fˣ × F) : moved a ((x, v) :: T) = moved a T := by
  refine congrArg (fun s : Finset F => s.toList.map _) ?_
  cases x
  · ext u; simp at h; simp [hashed]; grind
  · simp [hashed]
include hL
/-- The side of the points `αu + β`. -/
theorem start_points (hπ : Batch.IsSide π) {d : ℕ} (T : List ((X ⊕ F) × F)) (len : T.length ≤ m) (hd : T.countP (·.1.isRight) ≤ d)
    (pt : ∀ u ω, (sowing F m (m + 1)).side π (plantOf j m T) (.inl u) ω = ω.1.1.1 * u + ω.1.1.2) :
    mean ((sowing F m (m + 1)).draws (plantOf j m T)) (fun ω => excess H L (((sowing F m (m + 1)).rows _ ω.1 ω.2).map π)) ≤
      mean (unif (Fˣ × F)) (fun a => crowded H L (moved a T) (m + 1)) + (d * (2 * m + 1) : ℕ) * share H := by
  let all := (Finset.univ : Finset (plantOf j m T).2.1).toList
  let free (u : (plantOf j m T).2.1) : Bool := decide (u.1 ∈ hashed T)
  let mk : List (_ ⊕ Fin (m + 1)) := (all.filter (!free ·)).map .inl
  let fr : List (_ ⊕ Fin (m + 1)) := Finset.univ.toList.map .inr ++ (all.filter free).map .inl
  have e : Finset.univ.toList.Perm (mk ++ fr) := perm_sum.trans (by
    refine (((List.filter_append_perm free all).symm.trans List.perm_append_comm).map _ |>.append_right _).trans ?_
    rw [List.map_append, List.append_assoc]; exact List.perm_append_comm.append_left _)
  have h₁ : mk.length ≤ d := by
    refine le_trans ?_ (hd.trans' (List.countP_eq_length_filter.trans (List.length_map (·.2)).symm).ge)
    rw [List.length_map, ← List.length_map Subtype.val]
    refine ((((Finset.nodup_toList _).filter _).map Subtype.val_injective).subperm fun u hu => ?_).length_le
    obtain ⟨⟨u, hu'⟩, hf, rfl⟩ := List.mem_map.1 hu
    rw [plantOf, dif_pos ((List.toFinset_card_le _).trans (by simpa using len))] at hu'
    obtain ⟨⟨x | x, v⟩, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hu')
    · simp [free, hashed] at hf; exact absurd hx (hf x)
    · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hx, rfl⟩, rfl⟩
  have h₂ : mk.length + fr.length ≤ 2 * m + 1 := by
    rw [← List.length_append, ← e.length_eq]; have := (plantOf j m T).2.2; simp; omega
  refine (mean_mono _ fun ω _ => excess_le H hL (g := (mk.map ((sowing F m (m + 1)).side π _)).map (· ω) ++ [])
    (f := (fr.map ((sowing F m (m + 1)).side π _)).map (· ω) ++ []) (by
      rw [Batch.rows_side, List.append_nil, List.append_nil, ← List.map_append, ← List.map_append]; exact (e.map _).map _)).trans ?_
  rw [mean_add]
  refine add_le_add ?_ (((sowing F m (m + 1)).mixed_rows hπ H _ e [] []).trans ?_)
  · rw [mean_draws]
    refine mean_mono _ fun a _ => le_trans ?_ ((crowded_step H _ (free_pairs (m := m + 1) hπ H (plantOf j m T) a) L (moved a T) 0).trans_eq
      (by simp))
    simp only [rest, mean_bind, mean_map]
    refine mean_mono _ fun x _ => mean_mono _ fun v _ => crowded_mono H L (fun y => ?_) le_rfl
    simp only [fr, List.map_append, List.append_nil, load_append]
    refine add_le_add le_rfl (le_of_eq_of_le ?_ (load_sub H _ (l := (all.filter free).map Subtype.val)
      (((Finset.nodup_toList _).filter _).map Subtype.val_injective) (fun u => by simp [free]) y))
    simp [Function.comp_def, pt]
  · simp only [mixed, pairs, cross, List.map_nil, List.sum_nil, List.length_nil, zero_add, zero_mul, add_zero, mul_zero]
    gcongr
/-- The side of the labels. -/
theorem start_values (c : Plant F m) (hπ : π = Prod.fst ∧ c.1 = true ∨ π = Prod.snd ∧ c.1 = false) :
    mean ((sowing F m (m + 1)).draws c) (fun ω => excess H L (((sowing F m (m + 1)).rows c ω.1 ω.2).map π)) ≤
      crowded H L [] (2 * m + 1) := by
  have := c.2.2
  rcases hπ with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · refine (mean_mono _ fun ω _ => excess_le H hL (g := []) (f := ((Finset.univ.toList.map Sum.inl).map
      fun i (v : c.2.1 ⊕ Fin (m + 1) → F) => v i).map (fun g => g ω.2) ++
      (Finset.univ.toList.map fun i (x : Fin (m + 1) → F) => x i).map (fun g => g ω.1.2)) ?_).trans ?_
    · rw [Batch.rows_side]
      refine ((perm_sum.map _).map _).trans (.of_eq ?_)
      simp [Function.comp_def, Batch.side, sowing, entry, e]
    simp only [mixed, pairs, cross, List.map_nil, List.sum_nil, add_zero, mean_draws, rest, mean_bind, mean_map]
    refine mean_le _ fun a _ => (mean_mono _ fun x _ => crowded_step H _
      (free_table H _ ((Finset.nodup_toList _).map Sum.inl_injective)) ..).trans ?_
    refine le_trans (le_of_eq ?_) ((crowded_step H _ (free_table H (J := Fin (m + 1)) _ (Finset.nodup_toList Finset.univ)) L [] c.2.1.card).trans
      (crowded_mono H L (fun _ => le_rfl) (by simp; omega)))
    simp
  · refine (mean_mono _ fun ω _ => excess_le H hL (g := []) 
      (f := (Finset.univ.toList.map fun i (v : c.2.1 ⊕ Fin (m + 1) → F) => v i).map (fun g => g ω.2) ++ []) ?_).trans ?_
    · rw [Batch.rows_side]
      refine .of_eq ?_
      simp only [List.map_map, List.nil_append, List.append_nil]
      exact List.map_congr_left fun i _ => by cases i <;> simp [Batch.side, sowing, entry, e]
    simp only [mixed, pairs, cross, List.map_nil, List.sum_nil, add_zero, Batch.draws, mean_bind, mean_map]
    exact mean_le _ fun a _ => (crowded_step H _ (free_table H _ (Finset.nodup_toList _)) ..).trans
      (crowded_mono H L (fun _ => le_rfl) (by simp; omega))
omit hL

theorem tightPlantedGeneration : TightPlantedGeneration := by
  intro X K S F Z V _ _ _ _ _ _ inn out ν j q h m d D cq cm cd
  replace cm : Law.Calls hashing D m := by convert cm using 1; funext c; rcases c with _ | ((_ | _) | _) | _ | _ <;> rfl
  replace cd : Law.Calls naming D d := by convert cd using 1; funext c; rcases c with _ | ((_ | _ | _) | _) | _ | _ <;> rfl
  have main : Below inn out q (2 * m + 1) d
      |ideally fun P => Transparency.planted (sown ν) (keyed inn out P) (planter j m (fixing P D))| := by
    simp only [planted_eq]
    refine below fun l l' hl hl' hq => ?_
    have := (sowing F m (m + 1)).load_bound inn out (sown ν) ((fun r => r.1 ∧ ∀ b, r.2 = .inr b → ¬ b.1.failed) <$>
      D.serve (passing (plantHost j m)) (.inl ([], []))) (q := q) (n := 1) (r := 2 * m + 1) (d := d)
      (fun c => by have := c.2.2; simp; omega) (calls_map _ (calls_serve (fun _ => 0) ?_ _ cq))
      (by convert calls_map _ (calls_serve (fun t => (Sum.isLeft t).toNat) (host_batches j m) (.inl ([], [])) (calls_none D)) using 1
          exacts [funext fun c => by rcases c with _ | _ | _ <;> rfl, rfl]) (fun s hs π hπ H L hL P => ?_) l l' hl hl' hq
    · simp only [planter, serve_fixing]
      simp only [fixing, via_map, mul_one] at this ⊢
      exact this
    · rintro (z | c) t n
      · simp [passing, Law.Spends, call, Prog.map_eq, Prog.bind]
      · exact spends_right spends_none
    obtain rfl : s = ((fun _ => none, column []), fun _ => none) := by
      have : (sown (X := X) (S := S) (F := F) ν).start = .pure ((fun _ => none, column []), fun _ => none) := by
        simp only [sown, Transparency.world, Nizk.rom, Core.beside, Env.random]
        erw [PMF.pure_bind, PMF.pure_map, PMF.pure_map]; rfl
      exact (PMF.mem_support_pure_iff ..).1 (this ▸ hs)
    rw [mean_lawWith_map, mul_one, show (sown ν).answer = _ from answer_eq .., ← crowded_nil]
    by_cases pt : π = Prod.fst ∧ j.bodd = true ∨ π = Prod.snd ∧ j.bodd = false
    · exact sown_le ν j m (d := d) P (fun W => excess H L (W.flatten.map π)) (by simp) (fun _ _ => _) (by simp) (by simp)
        (fun T r _ _ => le_add_right (by simpa using start_values m H hL _ pt)) D [] [] [] _ _ m d cm cd (by simp) (by simp)
    refine (sown_le ν j m (d := d) P (fun W => excess H L (W.flatten.map π)) (by simp) (fun T r => mean (unif (Fˣ × F))
      (fun a => crowded H L (moved a T) (m + 1 + r)) + (d * (2 * m + 1) : ℕ) * share H) (fun T x r => ?_) (fun T x v r e => ?_)
      (fun T r a b => ?_) D [] [] [] _ _ m d cm cd (by simp) (by simp)).trans_eq ?_
    · rw [mean_add_const, mean_comm]; gcongr; exact mean_mono _ fun a _ => moved_new ..
    · simp only [moved_old T x v e]; gcongr; exact mean_mono _ fun a _ => crowded_mono H L (fun _ => le_rfl) (by omega)
    · simp only [List.flatten_singleton]
      refine le_trans (start_points j m H hL hπ T a b fun u ω => ?_)
        (add_le_add_left (mean_mono _ fun a _ => crowded_mono H L (fun _ => le_rfl) (Nat.le_add_right (m + 1) r)) _)
      rcases hπ with rfl | rfl <;> cases e : j.bodd <;> simp [e] at pt <;> simp only [Batch.side, sowing, entry, plantOf, e] <;> rfl
    · simp [moved, hashed, show m + 1 + m = 2 * m + 1 by ring]
  refine ⟨main, fun ea ch => main.mono (sub_le_iff_le_add.2 (ideally_near fun P => (freshPlanted X Z K S F V (keyed inn out P) ν j m
    (fixing P D)).1 h (ea P) (calls_fixing P (by rintro (((c | c) | c) | _ | _) <;> rfl) ch)
      (calls_fixing P (by rintro (((c | c) | c) | _ | _) <;> rfl) cm)))⟩
end Vrf.Transparency.Ideal
