import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158813_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [11, 2]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158813_aux

theorem PEqualNP.Outside.L_meta_158813 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481138925816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158813_aux.witness, PEqualNP.Outside.L_meta_158813_aux.basis, by decide, ?_⟩
  decide +kernel
