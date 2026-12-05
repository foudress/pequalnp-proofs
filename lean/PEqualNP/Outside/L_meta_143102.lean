import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143102_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143102_aux

theorem PEqualNP.Outside.L_meta_143102 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459565876492378624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143102_aux.witness, PEqualNP.Outside.L_meta_143102_aux.basis, by decide, ?_⟩
  decide +kernel
