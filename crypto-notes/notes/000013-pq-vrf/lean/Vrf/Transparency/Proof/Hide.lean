import Vrf.Transparency.Proof.Honest
/-! # From the prover to the simulator, and keys that open ideal public keys -/
noncomputable section
namespace Vrf.Transparency.Labelling
open Classical Common Vrf.Nizk Vrf.Core Function
open scoped ENNReal
variable {G X U Y Key Pub Z P K S α β τ : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} {pubs : S → List Pub} {sup : X → U → Prop}
  (Γ : System rel V P K) (a : Plan N)

theorem calls_patched (i : Γ.σ) (z : Z) : Law.Calls (fun _ => true) (Γ.patched i z) 1 := by
  unfold System.patched; cases Γ.set i z; exacts [Hop.calls_one _, trivial]
theorem calls_hashes {p : Prog Z V α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Asker.Fits (hashes p : Req R X U Key V P S α) n 0 :=
  ⟨calls_via_one (fun _ => Hop.calls_one _) h, calls_via_zero (fun _ => Hop.calls_call _ le_rfl) _⟩
theorem calls_others (p : Prog (G ⊕ X) (Pubs R X U) α) : Asker.Fits (others p : Req R X U Key V P S α) 0 0 :=
  ⟨calls_via_zero (fun _ => Hop.calls_call _ le_rfl) _, calls_via_zero (fun _ => Hop.calls_call _ le_rfl) _⟩
theorem askBack_fits {g np nv ns q n : ℕ} (law : Γ.Lawful g np nv ns) {F : Front R X U Y Key Pub V P S N α} (h : F.Fits q n) (u) :
    Asker.Fits (F.serve (L.askBack Γ a) u) (q + n * max np ns) n := by
  have step (c : Back ((G ⊕ X) ⊕ Z) X S N) u : Asker.Fits (L.askBack Γ a c u) ((c matches .pass (.inr _)).toNat + max np ns * (c matches .prove ..).toNat)
      (c matches .prove ..).toNat := by
    rcases c with ((c | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [askBack]
    · exact (Asker.Fits.other c).map _
    · exact ((calls_hashes (calls_patched Γ _ z)).map _).mono (by simp) le_rfl
    · exact (calls_others _).map _
    · exact (calls_others _).map _
    · exact .pure _
    · cases a.who j j' l
      · refine .map ?_ _
        cases u.1.wit j j'
        · exact .pure _
        · exact (calls_hashes (calls_via_one (calls_patched Γ _) (law.prove _ _))).mono (by simp) (by simp)
      · exact ((calls_hashes (law.simulate _ _)).map _).mono (by simp) (by simp)
      · exact ((Asker.Fits.prove _ _).map _).mono (by simp) (by simp)
  refine ⟨?_, calls_serve_le (fun c u => (step c u).2) h.2 u⟩
  have := calls_serve Finset.univ (fun (b : Bool) (c : Back ((G ⊕ X) ⊕ Z) X S N) => if b then c matches .pass (.inr _) else c matches .prove ..)
    (fun b => if b then 1 else max np ns) (m := fun b => if b then q else n) (fun c u => by simpa using (step c u).1)
    (fun b _ => by cases b; exacts [h.2, h.1]) u
  simpa [mul_comm] using this
theorem lift_fits {W : Type} {RG : G → Type} {B : Asker RG V S (Option W) P α} {q n : ℕ} (h : B.Fits q n) :
    Asker.Fits (B.via lift) q n := by
  constructor
  · refine calls_via_one (fun c => ?_) h.1
    rcases c with g | z | ⟨s, _ | w⟩ <;> first | exact Hop.calls_call _ le_rfl | trivial
  · refine calls_via_one (fun c => ?_) h.2
    rcases c with g | z | ⟨s, _ | w⟩ <;> first | exact Hop.calls_call _ le_rfl | trivial

/-- A guess holds a key that opens a marked public key. -/
def test (read : K → Key × Key) (pubs : S → List Pub) (u : Held X Y Key Pub N × Γ.σ × Γ.State × List (S × Key × Key)) : Prop :=
  ∃ x ∈ u.2.2.1.asked.flatMap (Γ.guess u.2.2.1.sim), ∃ p ∈ pubs x.1, p ∈ u.1.marked ∧ (L.opens p (read x.2).1 ∨ L.opens p (read x.2).2)
/-- A request that goes to the layer below names a marked generation. -/
def Plan.Marks (a : Plan N) : Prop :=
  ∀ j j' late l, a.who j j' late = .ask → (late = false → l = false) → a.mark j l ∨ a.mark j' late
theorem served_marked (ha : Plan.Real a) (hm : Plan.Marks a) {F : Front R X U Y Key Pub V P S N α} {Post}
    (hF : Orderly L rel pubs sup Post F) (c : Prop) (o : Γ.State) :
    Leaves (fun r => ∀ x ∈ r.2.2.2.2, ∃ p ∈ pubs x.1, p ∈ r.2.1.marked ∧ (L.opens p x.2.1 ∨ L.opens p x.2.2))
      (L.game Γ a (sim Γ c) (o, []) F) := by
  refine leaves_mono (Order.Keeps.leaves (Inv := fun m u => L.Kept a m u.1 ∧
    ∀ x ∈ u.2.2.2, ∃ p ∈ pubs x.1, p ∈ u.1.marked ∧ (L.opens p x.2.1 ∨ L.opens p x.2.2)) (fun d m u ok i => ?_) hF ⟨L.kept_empty a, nofun⟩)
    fun r ⟨_, _, h⟩ => h.2
  suffices Leaves (fun r => ∀ x ∈ r.2.2.2.2, ∃ p ∈ pubs x.1, p ∈ u.1.marked ∧ (L.opens p x.2.1 ∨ L.opens p x.2.2)) (L.uni Γ a (sim Γ c) d u) from
    leaves_mono (leaves_and this (L.uni_kept Γ a _ d m u ok i.1)) fun r h => ⟨h.2.1, fun x hx =>
      (h.1 x hx).imp fun p hp => ⟨hp.1, h.2.2.2 hp.2.1, hp.2.2⟩⟩
  rcases d with ((d | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [uni, sim_serve, own_map, Functor.map_map]
  case key => exact i.2
  case prove =>
    refine leaves_map_iff.2 (leaves_own ?_)
    cases w : a.who j j' l <;> simp only [proveOf, sim_serve, Functor.map_map]
    · cases u.1.wit j j'
      · exact i.2
      · simp only [Option.elim, Functor.map_map]; exact Hop.leaves_map _ fun _ => i.2
    · exact Hop.leaves_map _ fun _ => i.2
    simp only [sim]; split
    swap; · exact i.2
    rw [Functor.map_map]
    refine Hop.leaves_map _ fun _ x hx => ?_
    simp only at hx
    split at hx
    swap; · exact i.2 x hx
    refine (List.mem_append.1 hx).elim (fun hx => ?_) (i.2 x)
    obtain ⟨l₀, p, p', g, g', ea, -, b, b'⟩ := ok
    obtain ⟨n, n'⟩ := ha j j' l l₀ w fun e => ea e _ _ _ g
    obtain ⟨k, hk, o⟩ := i.1.real _ _ _ g n
    obtain ⟨k', hk', o'⟩ := i.1.real _ _ _ g' n'
    simp [Held.wit, hk, hk'] at hx
    subst hx
    rcases hm j j' l l₀ w fun e => ea e _ _ _ g with h | h
    · exact ⟨p, b, i.1.mark _ _ _ g h, .inl o.1⟩
    · exact ⟨p', b', i.1.mark _ _ _ g' h, .inr o'.1⟩
  all_goals exact Hop.leaves_map _ fun _ => i.2

variable (E : Env G R) (νX : X → PMF U) (ν : (z : Z) → PMF (V z))
theorem pr_congr {Q : Type} {A : Q → Type} {E : Env Q A} {p p' : Prog Q A α} (e : E.law p = E.law p') (f : α → Prop) :
    E.Pr (f <$> p) = E.Pr (f <$> p') := by rw [Env.Pr, Env.Pr, Env.law_map, Env.law_map, e]
/-- One use of hiding. -/
theorem game_hides {g np nv ns q n : ℕ} {ε : ℕ → ℕ → ℝ} {read : K → Key × Key} (h1 : ¬ Γ.once) (law : Γ.Lawful g np nv ns)
    (hid : Γ.Hides ν ε) (hr : ∀ w, read (Γ.secret w) = w) (hs : ∀ x, ∀ u ∈ (νX x).support, sup x u)
    (ha : Plan.Real a) (hm : Plan.Marks a) {F : Front R X U Y Key Pub V P S N Prop} {Post} (hF : Orderly L rel pubs sup Post F) (fit : F.Fits q n) :
    |(world E νX ν).Pr (Prod.fst <$> L.game Γ a (raw Γ False) () F) -
      (world E νX ν).Pr (Prod.fst <$> L.game Γ a (sim Γ False) (Γ.first, []) F)| ≤
      ε (q + n * max np ns) n + (world E νX ν).Pr ((fun r => L.test Γ read pubs r.2) <$> L.game Γ a (sim Γ False) (Γ.first, []) F) := by
  have c₁ := L.game_check Γ a (raw Γ False) (raw Γ True) E νX ν hs ha rfl (fun σ w t s => by simp [raw, s]) hF ()
  have c₂ := L.game_check Γ a (sim Γ False) (sim Γ True) E νX ν hs ha rfl (fun σ w t s => by simp [sim, s]) hF (Γ.first, [])
  rw [pr_congr c₁, pr_congr c₂, pr_congr c₂]
  have := System.Hides.zk hid (Core.beside E (.random νX)) (lift_fits ((L.askBack_fits Γ a law fit (Held.empty, Γ.start)).map Prod.fst))
  rw [System.zk, ← Γ.forget_watch true, System.hit_eq, real_lift Γ h1, ideal_lift Γ h1, serve_map, serve_map, askBack_serve,
    askBack_serve] at this
  simp only [Functor.map_map] at this
  refine this.trans (add_le_add_right (pr_mono_leaves _ (leaves_mono (L.served_marked Γ a ha hm hF True _) ?_)) _)
  rintro r h ⟨x, hx, z, hz, gu⟩
  exact ⟨_, List.mem_flatMap.2 ⟨z, hz, gu⟩, by rw [hr]; exact h x hx⟩

variable (lo : Low V S (Key × Key) P τ)
theorem uni_fakes (c : Back ((G ⊕ X) ⊕ Z) X S N) (u : Held X Y Key Pub N × Γ.σ × τ) (j : Fin N) :
    Leaves (fun r => r.2.1.fakes j = u.1.fakes j) (L.uni Γ a lo c u) ∨ u.1.fakes j = none ∧ ∃ f : Pub → _,
      L.uni Γ a lo c u = f <$> left (left (L.fake j)) ∧ ∀ p, (f p).2.1.fakes j = some p := by
  rcases c with ((c | z) | ⟨i, l⟩ | ⟨i, l, x⟩ | i | ⟨σ, i, j', l⟩) <;> simp only [uni]
  case key => exact .inl rfl
  case label => exact .inl (leaves_map_iff.2 (leaves_left (leaves_mono (L.labelOf_leaves a i l x u.1) fun r e => congrFun e.2.1 j)))
  case pub =>
    rw [pubOf]; split <;> simp only [left_map, Functor.map_map]
    · by_cases e : j = i
      · subst e
        cases e : u.1.fakes j
        · exact .inr ⟨rfl, _, rfl, by simp⟩
        · exact .inl (by simp [leaves_pure])
      · exact .inl (Hop.leaves_map _ fun _ => by simp [e])
    · exact .inl (Hop.leaves_map _ fun _ => by simp)
  all_goals exact .inl (Hop.leaves_map _ fun _ => rfl)
theorem fake_opened {ε : ℝ} (hs : L.Stray ε) (W : Env _ (Hashes R X U V)) (F : Front R X U Y Key Pub V P S N α) (t : τ) (j : Fin N) :
    W.law ((fun r => ∃ p ∈ r.2.1.fakes j, ∃ k, L.opens p k) <$> L.game Γ a lo t F) True ≤ .ofReal ε := by
  rw [Env.law_true]
  refine mean_le _ fun e _ => ?_
  rw [mean_lawWith_map, game, mean_lawWith_serve]
  let Ψ (u : (Held X Y Key Pub N × Γ.σ × τ) × W.σ) : ℝ≥0∞ := (u.1.1.fakes j).elim (.ofReal ε) fun p => ind (∃ k, L.opens p k)
  refine (mean_mono _ fun r _ => ?_).trans (mean_lawWith_le_potential (Ψ := Ψ) (fun c u => ?_) F _)
  · simp only [Ψ]; cases r.2.1.1.fakes j <;> simp
  rw [Common.under, mean_map]
  rcases L.uni_fakes Γ a lo c u.1 j with h | ⟨h, f, e, hf⟩
  · exact mean_le _ fun r hr => by simp only [Ψ, lawWith_leaves h _ r hr, le_refl]
  · rw [e, mean_lawWith_map, left, left, lawWith_via, lawWith_via]
    simp only [Ψ, h, hf, Option.elim]
    rw [← ENNReal.ofReal_toReal (mean_ind_ne_top _ _), mean_ind]
    exact ENNReal.ofReal_le_ofReal (hs _ _ _ j)
/-- If only ideal generations among `M` are marked, some key opens a marked public key with a chance of at most `|M| ε`. -/
theorem game_stray {ε : ℝ} (hs : L.Stray ε) (M : Finset (Fin N)) (hM : ∀ j l, a.mark j l → j ∈ M ∧ a.ideal j l)
    (W : Env _ (Hashes R X U V)) (F : Front R X U Y Key Pub V P S N α) (t : τ) :
    W.Pr ((fun r => ∃ p ∈ r.2.1.marked, ∃ k, L.opens p k) <$> L.game Γ a lo t F) ≤ M.card * ε := by
  have ε0 : 0 ≤ ε := by
    obtain ⟨e, -⟩ := W.start.support_nonempty
    exact le_trans ENNReal.toReal_nonneg (hs _ (fun c => W.answer (.inl (.inl c))) e 0)
  have inv : Leaves (fun r => ∀ p ∈ r.2.1.marked, ∃ j ∈ M, r.2.1.fakes j = some p) (L.game Γ a lo t F) := by
    refine leaves_serve (Inv := fun u : Held X Y Key Pub N × Γ.σ × τ => ∀ p ∈ u.1.marked, ∃ j ∈ M, u.1.fakes j = some p)
      (fun c u h => ?_) F nofun
    rcases c with ((c | z) | ⟨i, l⟩ | ⟨i, l, x⟩ | i | ⟨σ, i, j', l⟩) <;> simp only [uni]
    case key => exact h
    case label => exact leaves_map_iff.2 (leaves_left (leaves_mono (L.labelOf_leaves a i l x u.1) fun r e => e.2.1 ▸ e.2.2.1 ▸ h))
    case pub =>
      rw [pubOf]; split <;> rename_i c <;> simp only [left_map, Functor.map_map, leaves_map_iff, Held.note_marked, Held.note_fakes]
      · refine leaves_left (leaves_left (leaves_mono (A := fun p => ∀ q ∈ u.1.fakes i, p = q) ?_ fun p e q hq => ?_))
        · cases u.1.fakes i
          · exact leaves_mono (Hop.leaves_true _) fun _ _ => nofun
          · simp [leaves_pure]
        have old (hq : q ∈ u.1.marked) : ∃ j ∈ M, update u.1.fakes i (some p) j = some q := by
          obtain ⟨j, hj, e'⟩ := h q hq
          refine ⟨j, hj, ?_⟩
          by_cases n : j = i
          · subst n; simp [e q e']
          · simpa [n]
        split at hq
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact ⟨i, (hM i l ‹_›).1, by simp⟩
          · exact old hq
        · exact old hq
      · simp only [if_neg fun m => c (hM i l m).2]
        exact leaves_mono (Hop.leaves_true _) fun _ _ => h
    all_goals exact Hop.leaves_map _ fun _ => h
  refine (pr_mono_leaves W (B := fun r => ∃ j ∈ M, ∃ p ∈ r.2.1.fakes j, ∃ k, L.opens p k) (leaves_mono inv ?_)).trans ?_
  · rintro r h ⟨p, hp, o⟩
    obtain ⟨j, hj, e⟩ := h p hp
    exact ⟨j, hj, p, e, o⟩
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [Env.law_map, ← mean_ind_true, mean_map]
  refine (mean_ind_exists_le M _ _).trans ((Finset.sum_le_card_nsmul _ _ (.ofReal ε) fun j _ => ?_).trans_eq ?_)
  · have := L.fake_opened Γ a lo hs W F t j
    rwa [Env.law_map, ← mean_ind_true, mean_map] at this
  · rw [ENNReal.ofReal_mul (by positivity)]; simp
end Vrf.Transparency.Labelling
