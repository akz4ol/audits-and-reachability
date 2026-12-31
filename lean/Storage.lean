import Union
import Asymptotic
namespace SpaceBound
open Classical Real Finset
noncomputable section
variable {n k d R : ℕ}
def unpack (r : Records n d R) (j : Fin d) : Finset (Fin n × Fin n) :=
  univ.filter fun a => ∃ i, r i = some (a.1,a.2,j)

lemma pack (H : Fin d → Finset (Fin n × Fin n)) (cap : ∀ j, (H j).card ≤ 2^k*n) :
    ∃ r : Records n d (2^k*d), ∀ j, unpack r j = H j := by
  let T := (j : Fin d) × ↥(H j)
  have bound : Fintype.card T ≤ Fintype.card (Fin (n*(2^k*d))) := by
    unfold T
    rw [Fintype.card_sigma,Fintype.card_fin]
    apply (sum_le_sum (fun j _ => (Fintype.card_coe (H j)).trans_le (cap j))).trans
    simp; exact le_of_eq (by ring)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le bound
  let code : T → Option (Fin n × Fin n × Fin d) :=
    fun z => some (z.2.val.1,z.2.val.2,z.1)
  let r : Records n d (2^k*d) := Function.extend f code (fun _ => none)
  refine ⟨r,fun j => ?_⟩
  ext a
  simp only [unpack,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : ∃ z, f z = i
    · obtain ⟨⟨j',⟨e,he⟩⟩,rfl⟩ := h
      unfold r at hi
      rw [f.injective.extend_apply] at hi
      simp [code] at hi
      obtain ⟨h1,h2,h3⟩ := hi
      have eq : e = a := Prod.ext h1 h2
      subst e; subst j'; exact he
    · simp [r,h] at hi
  · intro h
    refine ⟨f ⟨j,a,h⟩,?_⟩
    unfold r
    rw [f.injective.extend_apply]

theorem decoder_bound (hn : 2 ≤ n) (hd : d ≤ n) (s : Fin n) (k : ℕ) :
    ∃ (B : ℕ) (decode : Msg B → Fin d → Finset (Fin n × Fin n)),
    (B:ℝ) ≤ (7/log 2)*n*(↑(2^k*d : ℕ))*log n ∧
    ∀ E : Fin d → Finset (Fin n × Fin n),
    (∀ j, ∃ H : Finset (Fin n × Fin n), H ⊆ E j ∧ H.card ≤ 2^k*n ∧
      ∀ F : Finset (Fin n × Fin n), F.card ≤ k → ∀ v, paths (E j) F s v → paths H F s v) →
    ∃ m : Msg B, ∀ j (F : Finset (Fin n × Fin n)), F.card ≤ k → ∀ v, paths (decode m j) F s v ↔ paths (E j) F s v := by
  obtain ⟨B,⟨f⟩,bound⟩ := upper_records (R := 2^k*d) hn hd
  refine ⟨B,Function.extend f unpack (fun _ _ => ∅),bound,?_⟩
  intro E hs
  choose H sub cap ok using hs
  obtain ⟨r,h⟩ := pack H cap
  refine ⟨f r,?_⟩
  rw [f.injective.extend_apply]
  intro j F hf v
  rw [h j]
  exact ⟨paths_mono (sub j),ok j F hf v⟩
#print axioms decoder_bound
