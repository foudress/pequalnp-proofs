import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160442_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160442_aux

theorem PEqualNP.Outside.L_meta_160442 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394967768858623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160442_aux.witness, PEqualNP.Outside.L_meta_160442_aux.basis, by decide, ?_⟩
  decide +kernel
