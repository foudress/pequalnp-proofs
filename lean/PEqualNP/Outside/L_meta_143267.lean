import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143267_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [0, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143267_aux

theorem PEqualNP.Outside.L_meta_143267 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382478277370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143267_aux.witness, PEqualNP.Outside.L_meta_143267_aux.basis, by decide, ?_⟩
  decide +kernel
