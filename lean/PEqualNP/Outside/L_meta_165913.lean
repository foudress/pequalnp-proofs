import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165913_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [12, 9]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165913_aux

theorem PEqualNP.Outside.L_meta_165913 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148895637329936383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_165913_aux.witness, PEqualNP.Outside.L_meta_165913_aux.basis, by decide, ?_⟩
  decide +kernel
