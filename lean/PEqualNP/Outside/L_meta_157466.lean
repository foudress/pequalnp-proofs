import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157466_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [10, 0]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157466_aux

theorem PEqualNP.Outside.L_meta_157466 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12261800035687115264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157466_aux.witness, PEqualNP.Outside.L_meta_157466_aux.basis, by decide, ?_⟩
  decide +kernel
