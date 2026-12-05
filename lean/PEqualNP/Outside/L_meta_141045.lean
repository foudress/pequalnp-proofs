import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141045_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [5, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141045_aux

theorem PEqualNP.Outside.L_meta_141045 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072109424640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141045_aux.witness, PEqualNP.Outside.L_meta_141045_aux.basis, by decide, ?_⟩
  decide +kernel
