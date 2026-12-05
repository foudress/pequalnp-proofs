import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146096_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146096_aux

theorem PEqualNP.Outside.L_meta_146096 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446722963945286860 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_146096_aux.witness, PEqualNP.Outside.L_meta_146096_aux.basis, by decide, ?_⟩
  decide +kernel
