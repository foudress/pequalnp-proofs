import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147291_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147291_aux

theorem PEqualNP.Outside.L_meta_147291 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422817604029688320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147291_aux.witness, PEqualNP.Outside.L_meta_147291_aux.basis, by decide, ?_⟩
  decide +kernel
