import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146402_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146402_aux

theorem PEqualNP.Outside.L_meta_146402 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892231585287168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_146402_aux.witness, PEqualNP.Outside.L_meta_146402_aux.basis, by decide, ?_⟩
  decide +kernel
