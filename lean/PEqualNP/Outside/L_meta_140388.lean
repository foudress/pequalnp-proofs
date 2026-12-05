import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140388_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [8, 0]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140388_aux

theorem PEqualNP.Outside.L_meta_140388 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12587190073757969066 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140388_aux.witness, PEqualNP.Outside.L_meta_140388_aux.basis, by decide, ?_⟩
  decide +kernel
