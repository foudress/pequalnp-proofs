import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151939_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 1]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151939_aux

theorem PEqualNP.Outside.L_meta_151939 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750495668128975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151939_aux.witness, PEqualNP.Outside.L_meta_151939_aux.basis, by decide, ?_⟩
  decide +kernel
