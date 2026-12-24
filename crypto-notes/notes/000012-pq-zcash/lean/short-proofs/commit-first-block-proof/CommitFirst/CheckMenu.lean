import CommitFirst.OneTreeStep
/-! One menu on a lane for images checked by Ok and one-tree images checked by Ok1, one bound. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open SampledLists UniformProbability LayoutChecks
attribute [local irreducible] Pr
variable {lane lam Q : ℕ} {α : Type} {Adm one : D4 → Prop}
theorem menu_rom {ε : ℚ} (e : 0 ≤ ε) (img : D4 → Sh) (f f' : D4 → Tx → Array Ln → ℕ) (P P' : D4 → Tr → Prop)
    (safe : ∀ c, Adm c → (img c).lane = lane ∧ (¬ one c → (∀ r ∈ (img c).rounds, r.ok) ∧ ((img c).rounds.map (·.k)).sum ≤ 4096 ∧ HB ε (img c).rounds 0 (P c)) ∧
      (one c → (∀ r ∈ (img c).rounds1, r.ok) ∧ ((img c).rounds1.map (·.k)).sum ≤ 4096 ∧ HB ε (img c).rounds1 1 (P' c))) (W : OP α) (d : W.Dep Q) :
    Pr (fun G => let L := W.log G []; ¬ ∀ c R, Adm c →
      (¬ one c → (check (img c) c (f c) R).In G L → (check (img c) c (f c) R).run G = 0 → ∃ a ∈ chP G lane (msgs (img c) R) 0 c, let τ := trOf (img c) L R a
        P c τ ∧ f c τ.1 R.col = 0 ∧ range (img c) τ.1 ∧ ∀ o ∈ ops (img c) R τ.1, tb (unf L o.top) o.path.length o.w o.x = some (pad o.col o.w)) ∧
      (one c → (check1 (img c) c (f' c) R).In G L → (check1 (img c) c (f' c) R).run G = 0 → ∃ a ∈ chP G lane (msgs1 (img c) R) 0 c, let τ := trOf1 (img c) L R a
        P' c τ ∧ f' c τ.1 R.col = 0 ∧ range1 (img c) τ.1 ∧ ∀ o ∈ ops1 (img c) τ.1 R, tb (unf L o.top) o.path.length o.w o.x = some (pad o.col o.w))) ≤
      Q * (ε + (2 * Q + 1) / 2 ^ 256) := by
  classical
  let root : D4 → Pos := fun c => if Adm c then if one c then ⟨(img c).rounds1, 1, 0, [], P' c⟩ else ⟨(img c).rounds, 0, 0, [], P c⟩ else .dead
  have rs : ∀ c, (root c).Safe ε := fun c => by
    unfold root; split_ifs with a y; exacts [((safe c a).2.2 y).imp_right (·.2), ((safe c a).2.1 y).imp_right (·.2), dead_safe]
  refine (Pr_mono fun G n g => n fun c R ad => ?_).trans (log_goodUniform (S := fun t => (pos lane root t).Safe ε) e dead_safe
    (fun z a l r h => Pos.Safe.nx e (by split; exacts [rs _, h]) _) W d)
  clear n; generalize W.log G [] = L at *
  have l := (safe c ad).1
  refine ⟨fun y0 i r => ?_, fun y0 i r => ?_⟩
  · have n := ((safe c ad).2.1 y0).2.1
    have k : root c = ⟨(msgs (img c) R).map (·.1), 0, 0, [], P c⟩ := by rw [msgs_fst]; exact (if_pos ad).trans (if_neg y0)
    rw [check, l] at i r; rw [chain_run] at r
    rcases h : chP G lane (msgs (img c) R) 0 c with _ | a <;> rw [h] at r; · cases r
    obtain ⟨u, v⟩ := chain_in g _ _ _ _ 0 (P c) i (by rw [← msgs_fst _ R, List.map_map] at n; rw [Nat.zero_add]; exact n) k (k ▸ rs c) a h
    simp only [List.reverse_nil, List.nil_append, Option.map_some] at u r
    split at r; swap; · cases r
    rename_i y; replace u := (if_pos y) ▸ u
    have := opens_in g (f := fun ok => if ok then f c _ R.col else 3) _ u (by rw [r]; simp)
    refine ⟨a, rfl, v _ fun j x w => ⟨?_, by simp [trOf, w], ?_⟩, this.1.symm.trans r, y.2.2, this.2⟩
    · simp only [trOf, Nat.zero_add, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map, w, Option.map_some, Option.getD_some]
      simp only [msgs, List.getElem?_mapIdx, Option.map_eq_some_iff] at w
      obtain ⟨_, -, rfl⟩ := w; exact (pad_pad ..).symm
    · simp only [trOf, Nat.zero_add, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map]; cases a[j]? <;> rfl
  · have n := ((safe c ad).2.2 y0).2.1
    have k : root c = ⟨(msgs1 (img c) R).map (·.1), 1, 0, [], P' c⟩ := by rw [msgs1_fst]; exact (if_pos ad).trans (if_pos y0)
    rw [check1, l] at i r; rw [chain_run] at r
    rcases h : chP G lane (msgs1 (img c) R) 0 c with _ | a <;> rw [h] at r; · cases r
    obtain ⟨u, v⟩ := chain_in g _ _ _ _ 1 (P' c) i (by rw [← msgs1_fst _ R, List.map_map] at n; rw [Nat.zero_add]; exact n) k (k ▸ rs c) a h
    simp only [List.reverse_nil, List.nil_append, Option.map_some] at u r
    split at r; swap; · cases r
    rename_i y; replace u := (if_pos y) ▸ u
    have := opens_in g (f := fun ok => if ok then f' c _ R.col else 3) _ u (by rw [r]; simp)
    refine ⟨a, rfl, v _ fun j x w => ⟨?_, by simp [trOf1, w], ?_⟩, this.1.symm.trans r, y.2, this.2⟩
    · simp only [trOf1, dup, Nat.add_comm 1, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map, w, Option.map_some, Option.getD_some]
      simp only [msgs1, List.getElem?_mapIdx, Option.map_eq_some_iff] at w
      obtain ⟨_, -, rfl⟩ := w; exact (pad_pad ..).symm
    · simp only [trOf1, dup, Nat.add_comm 1, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map]; cases a[j]? <;> rfl
attribute [local irreducible] check check1 chP parseF
variable [Fact (cOk = true)] {img : D4 → Img} {Wit : D4 → (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop}
/-- **one menu**: one c says which check the node runs for cid c -/
theorem menu_step (H : ∀ c, Adm c → ((¬ one c → (img c).Ok) ∧ (one c → (img c).Ok1)) ∧ (img c).s.lane = lane ∧ lam ≤ (img c).s.lam ∧
      ∀ x v, RelF (img c).b (parseF (img c).b) (cnOf (img c).l) v x → Wit c x v) (W : OP α) (d : W.Dep Q) : Pr (fun G => let L := W.log G []; ¬ ∀ c R, Adm c →
    (¬ one c → let V := chkR (img c).s c (img c).b (some R); V.In G L → V.run G = 0 → ∃ a ∈ chP G lane (msgs (img c).s R) 0 c, (img c).Got (Wit c) (trOf (img c).s L R a)) ∧
    (one c → let V := chkR1 (img c).s c (img c).b (some R); V.In G L → V.run G = 0 → ∃ a ∈ chP G lane (msgs1 (img c).s R) 0 c, (img c).Got1 (Wit c) (trOf1 (img c).s L R a))) ≤
    Q * (1 / 2 ^ lam + (2 * Q + 1) / 2 ^ 256) := by
  refine le_trans (Pr_mono ?_) (menu_rom (Adm := Adm) (one := one) (by positivity) (fun c => (img c).s) (fun c t col => verdict (alg (img c).s (img c).b t col))
    (fun c t col => verdict (alg1 (img c).s t (img c).b col)) _ _ (fun c h => have k := H c h; have e : (1 : ℚ) / 2 ^ (img c).s.lam ≤ 1 / 2 ^ lam := by gcongr; exacts [one_le_two, k.2.2.1]
      ⟨k.2.1, fun y => have a := Img.adm (k.1.1 y); ⟨a.2.2.2.2, a.2.2.2.1, (Img.safe (k.1.1 y) k.2.2.2).le e⟩,
        fun y => have a := Img.adm1 (k.1.2 y); ⟨a.2.2.2.2, a.2.2.2.1, (Img.safe1 (k.1.2 y) k.2.2.2).le e⟩⟩) W d)
  exact fun _ x k => x fun c R u => ⟨fun z v w => have ⟨a, q, y⟩ := (k c R u).1 z v w; ⟨a, q, y.1 _ y.2.1 y.2.2.1 (opd y.2.2.1 y.2.2.2)⟩,
    fun z v w => have ⟨a, q, y⟩ := (k c R u).2 z v w; ⟨a, q, y.1 ⟨dup01 _, dup01 _⟩ _ y.2.1 y.2.2.1 (opd1 y.2.2.1 y.2.2.2)⟩⟩
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.menu_step
