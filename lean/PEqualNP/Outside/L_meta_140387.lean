import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140387_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140387_aux

theorem PEqualNP.Outside.L_meta_140387 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1513209475148808192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140387_aux.witness, PEqualNP.Outside.L_meta_140387_aux.basis, by decide, ?_⟩
  decide +kernel
