import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159357_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159357_aux

theorem PEqualNP.Outside.L_meta_159357 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709486079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159357_aux.witness, PEqualNP.Outside.L_meta_159357_aux.basis, by decide, ?_⟩
  decide +kernel
