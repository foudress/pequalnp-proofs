import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143888_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143888_aux

theorem PEqualNP.Outside.L_meta_143888 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699749188032266239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143888_aux.witness, PEqualNP.Outside.L_meta_143888_aux.basis, by decide, ?_⟩
  decide +kernel
