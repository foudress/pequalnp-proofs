import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169029_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169029_aux

theorem PEqualNP.Outside.L_meta_169029 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18399456277613248511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169029_aux.witness, PEqualNP.Outside.L_meta_169029_aux.basis, by decide, ?_⟩
  decide +kernel
