import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144244_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144244_aux

theorem PEqualNP.Outside.L_meta_144244 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378925161673854735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144244_aux.witness, PEqualNP.Outside.L_meta_144244_aux.basis, by decide, ?_⟩
  decide +kernel
