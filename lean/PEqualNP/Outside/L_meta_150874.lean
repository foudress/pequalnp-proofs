import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150874_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150874_aux

theorem PEqualNP.Outside.L_meta_150874 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422724142689157120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_150874_aux.witness, PEqualNP.Outside.L_meta_150874_aux.basis, by decide, ?_⟩
  decide +kernel
