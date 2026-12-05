import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157966_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157966_aux

theorem PEqualNP.Outside.L_meta_157966 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818334190840575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157966_aux.witness, PEqualNP.Outside.L_meta_157966_aux.basis, by decide, ?_⟩
  decide +kernel
