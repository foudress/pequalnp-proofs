import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151126_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151126_aux

theorem PEqualNP.Outside.L_meta_151126 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348595698577408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151126_aux.witness, PEqualNP.Outside.L_meta_151126_aux.basis, by decide, ?_⟩
  decide +kernel
