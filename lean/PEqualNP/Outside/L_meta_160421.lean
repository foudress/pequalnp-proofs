import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160421_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160421_aux

theorem PEqualNP.Outside.L_meta_160421 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892597513136640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_160421_aux.witness, PEqualNP.Outside.L_meta_160421_aux.basis, by decide, ?_⟩
  decide +kernel
