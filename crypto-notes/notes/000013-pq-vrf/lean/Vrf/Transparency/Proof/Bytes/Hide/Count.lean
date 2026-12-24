import Vrf.Transparency.Proof.Bytes.Hide.Jobs
import Vrf.Vole.Proof.Hide.CountCrowd
import Vrf.Vole.Proof.Hide.Top
/-! # The parts of the bad event -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Sound Function Nizk
open Fintype (card)
open scoped ENNReal
variable {cap cn : ℕ} {h : ∀ long, Builds long} {D t n : ℕ} {L : List (St × Wit)} {l : Sim h cap D cn} {log asked : Lg cap}

def cnt (l : Sim h cap D cn) (σ : ℕ) : ℕ := l.countP fun y => ∃ m ∈ y.2, m.σ.val = σ
def clash (J : List Done) (log : Lg cap) : Prop := (∃ j ∈ J, ∃ z ∈ log, j.ground z.1) ∨ ¬ J.Pairwise fun j j' => j.dig ≠ j'.dig
def meet (J : List Done) (log asked : Lg cap) : Prop :=
  (∃ j ∈ J, ∃ z ∈ log, (∃ e, z.1 = j.mark e) ∧ ∀ y ∈ asked, y.1 ≠ z.1) ∨ ¬ J.Pairwise fun j j' => ∀ e e', j.mark e ≠ j'.mark e'
theorem jobs_count (σ : ℕ) : ∀ (L : List (St × Wit)) (l : Sim h cap D cn), ((jobs L l).filter (·.σ = σ)).length ≤ cnt l σ
  | [], _ => by simp [jobs]
  | _ :: _, [] => by simp [jobs]
  | x :: L, ⟨s, m⟩ :: l => by
    rw [jobs, List.filter_append, List.length_append, cnt, List.countP_cons, add_comm]
    refine add_le_add (jobs_count σ L l) ?_
    rcases m with _ | m
    · exact Nat.zero_le _
    · by_cases e : m.σ.val = σ
      · rw [if_pos (decide_eq_true ⟨m, rfl, e⟩)]; exact List.length_filter_le ..
      · exact (congrArg List.length (List.filter_cons_of_neg (p := fun j : Done => decide (j.σ = σ)) (a := done s x.2 m l.length) (l := [])
          (mt of_decide_eq_true e))).trans_le (Nat.zero_le _)
theorem jobs_length : ∀ (L : List (St × Wit)) (l : Sim h cap D cn), (jobs L l).length ≤ l.length
  | [], _ => by simp [jobs]
  | _ :: _, [] => by simp [jobs]
  | x :: L, ⟨s, m⟩ :: l => by
    have := jobs_length L l
    rw [jobs, List.length_append, List.length_cons]
    rcases m with _ | m <;> simp only [Option.map, Option.toList, List.length_cons, List.length_nil] <;> omega
theorem jobs_k : ∀ {L : List (St × Wit)} {l : Sim h cap D cn}, L.map Prod.fst = l.map Sigma.fst → (jobs L l).Pairwise fun j j' => j.k ≠ j'.k
  | [], _, _ => by simp [jobs]
  | _ :: _, [], _ => by simp [jobs]
  | x :: L, ⟨s, none⟩ :: l, e => jobs_k (L := L) (l := l) (List.cons.inj e).2
  | x :: L, ⟨s, some m⟩ :: l, e => List.pairwise_cons.2 ⟨fun j hj => by
      obtain ⟨_, _, _, _, rfl, c, -⟩ := mem_jobs (List.cons.inj e).2 hj; exact c.ne', jobs_k (List.cons.inj e).2⟩
theorem seed_share {k} (hk : k < n) {p} (hp : p < 45056) (f : Ω cap n → Word 128) (hf : ∀ ω γ, f (update ω ⟨k, hk⟩ γ) = f ω) :
    mean (unif (Ω cap n)) (fun ω => ind (read (ω.at k).1.1 p = f ω)) ≤ (2 ^ 128)⁻¹ := by
  rw [mean_unif_update (A := fun _ => Cn cap) ⟨k, hk⟩]
  refine mean_le _ fun ω _ => ?_
  simp only [at_update, hf, mean_unif_prod, mean_const]
  rw [mean_unif_update (A := fun _ => Word 128) ⟨p, hp⟩]
  refine mean_le _ fun u _ => ?_
  simp only [read_update, if_true, mean_ind_eq, unif_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, le_refl]
theorem tree_salt {σ u z} (a : Item.treeAt σ u z) : z.salt = some σ := by obtain ⟨_, -, rfl | rfl⟩ := a <;> rfl
theorem tree_same {z : Pt} {σ σ' p p' : ℕ} {s s' : Word 128} (a : z = .tree σ p s ∨ z = .leaf σ p s) (b : z = .tree σ' p' s' ∨ z = .leaf σ' p' s') :
    p = p' ∧ s = s' := by
  rcases a with rfl | rfl <;> rcases b with b | b <;> simp only [Pt.tree.injEq, Pt.leaf.injEq, reduceCtorEq] at b <;> exact ⟨b.2.1, Fin.ext b.2.2⟩
variable (al : L.map Prod.fst = l.map Sigma.fst) (few : ∀ σ, cnt l σ ≤ t) (hn : l.length ≤ n)
include al few hn
theorem ghost_le : mean (unif (Ω cap n)) (fun ω => ind (∃ z ∈ log, ∃ j ∈ jobs L l, Item.treeAt j.σ (ω.at j.k).1.1 z.1)) ≤
    log.length * (t * (2 ^ 128)⁻¹) := by
  refine mean_exists_list_le _ _ _ fun z _ => ?_
  refine (mean_ind_mono _ (E' := fun ω => ∃ j ∈ (jobs L l).filter (·.σ = z.1.salt.getD 0), Item.treeAt j.σ (ω.at j.k).1.1 z.1)
    fun ω _ ⟨j, hj, a⟩ => ⟨j, List.mem_filter.2 ⟨hj, by rw [tree_salt a]; simp⟩, a⟩).trans
    ((mean_exists_list_le _ _ _ (ε := (2 ^ 128)⁻¹) fun j hj => ?_).trans (by gcongr; exact (jobs_count ..).trans (few _)))
  obtain ⟨_, _, _, k, rfl, c, -⟩ := mem_jobs al (List.mem_filter.1 hj).1
  by_cases e : ∃ σ p, ∃ s : Word 128, p < 45056 ∧ (z.1 = .tree σ p s ∨ z.1 = .leaf σ p s)
  · obtain ⟨σ, p, s, hp, e⟩ := e
    refine (mean_ind_mono _ fun ω _ ⟨p', _, a⟩ => ?_).trans (seed_share (c.trans_le hn) hp (fun _ => s) fun _ _ => rfl)
    rw [(tree_same e a).1]; exact (tree_same e a).2.symm
  · exact (mean_le _ fun ω _ => (ind_neg fun ⟨p, hp, a⟩ => e ⟨_, p, _, hp, a⟩).le).trans zero_le
theorem pairs_le : mean (unif (Ω cap n)) (fun ω => ind (∃ j ∈ jobs L l, ∃ j' ∈ jobs L l, j.k ≠ j'.k ∧
    ∃ z, Item.treeAt j.σ (ω.at j.k).1.1 z ∧ Item.treeAt j'.σ (ω.at j'.k).1.1 z)) ≤ n * (t * (45056 * (2 ^ 128)⁻¹)) := by
  refine (mean_exists_list_le _ _ _ fun j hj => ?_).trans (by gcongr; exact (jobs_length ..).trans hn)
  refine (mean_ind_mono _ (E' := fun ω => ∃ j' ∈ (jobs L l).filter (·.σ = j.σ), j.k ≠ j'.k ∧ ∃ p ∈ List.range 45056,
    read (ω.at j.k).1.1 p = read (ω.at j'.k).1.1 p) fun ω _ ⟨j', hj', ne, z, a, b⟩ => ⟨j', List.mem_filter.2 ⟨hj',
      decide_eq_true (Option.some.inj ((tree_salt b).symm.trans (tree_salt a)))⟩, ne, ?_⟩).trans
    ((mean_exists_list_le _ _ _ (ε := 45056 * (2 ^ 128)⁻¹) fun j' _ => ?_).trans (by gcongr; exact (jobs_count ..).trans (few _)))
  · obtain ⟨p, hp, a⟩ := a; obtain ⟨p', -, b⟩ := b
    exact ⟨p, List.mem_range.2 hp, (tree_same a b).2.trans (by rw [(tree_same a b).1])⟩
  obtain ⟨_, _, _, k, rfl, c, -⟩ := mem_jobs al hj
  by_cases ne : k ≠ j'.k
  · refine (mean_ind_mono _ fun ω _ a => a.2).trans ((mean_exists_list_le _ _ _ fun p hp => seed_share (c.trans_le hn) (List.mem_range.1 hp) _
      fun ω γ => by rw [at_update_ne _ _ _ ne.symm]).trans_eq (by rw [List.length_range]; rfl))
  · exact (mean_le _ fun ω _ => (ind_neg fun a => ne a.1).le).trans zero_le
omit al hn
theorem guessed {s w m e} {z : Σ z, Ans cap z} (hm : ⟨s, some m⟩ ∈ l) (hz : z.1 = (done s w m 0).mark e) :
    (s, ⟨_, (jobOf h D s).read (str h cap D s w)⟩) ∈ (system h D t cn).guess l z := by
  show _ ∈ List.take _ (List.flatMap _ l)
  have len (s) (m : Made h cap D cn s) : (((jobOf h D s).F.faker cn).guess m.σ m.π m.note z).length ≤ if m.σ.val = z.1.salt.getD 0 then 1 else 0 := by
    obtain ⟨z, v⟩ := z
    cases z <;> try exact Nat.zero_le _
    show List.length (dite ..) ≤ _
    split
    · next c => exact (if_pos c.1.symm).ge
    · exact Nat.zero_le _
  rw [List.take_of_length_le]
  · refine List.mem_flatMap.2 ⟨_, hm, List.mem_map.2 ⟨_, ?_, rfl⟩⟩
    obtain ⟨z, v⟩ := z
    cases hz
    have c : m.σ.val = m.σ.val ∧ ∃ k, prodNo k = prodNo e := ⟨rfl, e, rfl⟩
    refine (congrArg (_ ∈ ·) (dif_pos c)).mpr (List.mem_singleton.2 ?_)
    rw [Item.prodNo_inj c.2.choose_spec, bits_numb (at_inj _)]
    exact ((congrArg (· + _) (add_comm ..)).trans (add_cancel2 ..)).symm
  refine le_trans ?_ (few (z.1.salt.getD 0))
  clear hm few
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.flatMap_cons, List.length_append, cnt, List.countP_cons, add_comm]
    refine add_le_add ih ?_
    obtain ⟨s, _ | m⟩ := y
    · exact Nat.zero_le _
    · refine (List.length_map _).trans_le ((len s m).trans ?_)
      split
      · next c => rw [if_pos (decide_eq_true ⟨m, rfl, c⟩)]
      · exact Nat.zero_le _
omit few
/-- At the end: the bad event with no right guess. -/
theorem bad_le (ex : KeysExact) (al : (firsts h cap D L).map Prod.fst = l.map Sigma.fst) (hn : l.length ≤ n) (rl : ∀ x ∈ L, rel x.1 x.2) {N : ℕ}
    (hN : log.length ≤ N) : mean (unif (Ω cap n)) (fun ω => ind (bad L l log ω ∧
      ¬ ∃ x ∈ L, ∃ z ∈ asked, (x.1, x.2) ∈ (system h D t cn).guess l z)) ≤ ind (∃ y ∈ l, y.2 = none) + ind (clash (jobs (firsts h cap D L) l) log) +
      ind (meet (jobs (firsts h cap D L) l) log asked) + ind (∃ σ, t < cnt l σ) + (N * (t * (2 ^ 128)⁻¹) + n * (t * (45056 * (2 ^ 128)⁻¹))) := by
  by_cases a : ∃ y ∈ l, y.2 = none
  · exact (mean_ind_le_one ..).trans ((ind_pos a).ge.trans (by simp only [add_assoc]; exact le_self_add))
  by_cases b : clash (jobs (firsts h cap D L) l) log
  · exact (mean_ind_le_one ..).trans ((ind_pos b).ge.trans (le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))))
  by_cases c : meet (jobs (firsts h cap D L) l) log asked
  · exact (mean_ind_le_one ..).trans ((ind_pos c).ge.trans (le_add_self.trans (le_self_add.trans le_self_add)))
  by_cases d : ∃ σ, t < cnt l σ
  · exact (mean_ind_le_one ..).trans ((ind_pos d).ge.trans (le_add_self.trans le_self_add))
  have few σ : cnt l σ ≤ t := not_lt.1 fun e => d ⟨σ, e⟩
  refine le_trans ?_ ((add_le_add ((ghost_le (log := log) al few hn).trans (by gcongr)) (pairs_le al few hn)).trans le_add_self)
  refine le_trans (mean_ind_mono _ fun ω _ ⟨e, g⟩ => ?_) (mean_ind_or_le ..)
  rcases e with e | ⟨j, hj, z, hz, e | e | ⟨k, e⟩⟩ | e
  · exact (a e).elim
  · exact (b (.inl ⟨j, hj, z, hz, e⟩)).elim
  · exact .inl ⟨z, hz, j, hj, e⟩
  · refine (c (.inl ⟨j, hj, z, hz, ⟨k, e⟩, fun y hy o => ?_⟩)).elim
    obtain ⟨s, w, m, _, rfl, -, p, q⟩ := mem_jobs al hj
    obtain ⟨p, p'⟩ := List.mem_filter.1 p
    have := guessed few (w := w) q (o.trans e)
    rw [(str_honest ex (of_decide_eq_true p') (rl _ p)).2.1] at this
    exact g ⟨_, p, y, hy, this⟩
  · refine .inr (by_contra fun o => e ((((jobs_k al).and (not_not.1 fun p => b (.inr p))).and (not_not.1 fun p => c (.inr p))).imp_of_mem
      fun {j j'} hj hj' p => ⟨p.1.2, fun z q => ?_⟩))
    have mk {j} (m : j ∈ jobs (firsts h cap D L) l) (k) : (j.mark k).sort = 2 := by obtain ⟨_, _, _, _, rfl, -⟩ := mem_jobs al m; rfl
    have tr {σ u} (a : Item.treeAt σ u z) : z.sort ≠ 2 := by obtain ⟨_, -, rfl | rfl⟩ := a <;> nofun
    rcases q with ⟨q | ⟨k, q⟩, q' | ⟨k', q'⟩⟩
    exacts [o ⟨j, hj, j', hj', p.1.1, z, q, q'⟩, tr q (q' ▸ mk hj' k'), tr q' (q ▸ mk hj k), p.2 k k' (q.symm.trans q')]
end Vrf.Transparency.Bytes
