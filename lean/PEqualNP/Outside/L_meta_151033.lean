import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151033_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151033_aux

theorem PEqualNP.Outside.L_meta_151033 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681804458 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151033_aux.witness, PEqualNP.Outside.L_meta_151033_aux.basis, by decide, ?_⟩
  decide +kernel
