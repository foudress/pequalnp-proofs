import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142395_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [3, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142395_aux

theorem PEqualNP.Outside.L_meta_142395 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966858357981184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142395_aux.witness, PEqualNP.Outside.L_meta_142395_aux.basis, by decide, ?_⟩
  decide +kernel
