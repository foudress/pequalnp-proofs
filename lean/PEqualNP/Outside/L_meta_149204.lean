import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149204_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149204_aux

theorem PEqualNP.Outside.L_meta_149204 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085366410953097200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_149204_aux.witness, PEqualNP.Outside.L_meta_149204_aux.basis, by decide, ?_⟩
  decide +kernel
