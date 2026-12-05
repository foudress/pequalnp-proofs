import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160439_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [7, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160439_aux

theorem PEqualNP.Outside.L_meta_160439 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374685375881740543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160439_aux.witness, PEqualNP.Outside.L_meta_160439_aux.basis, by decide, ?_⟩
  decide +kernel
