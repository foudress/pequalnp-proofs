import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147401_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147401_aux

theorem PEqualNP.Outside.L_meta_147401 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (286332181 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_147401_aux.witness, PEqualNP.Outside.L_meta_147401_aux.basis, by decide, ?_⟩
  decide +kernel
