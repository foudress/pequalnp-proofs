import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141153_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141153_aux

theorem PEqualNP.Outside.L_meta_141153 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6129774099617091857 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141153_aux.witness, PEqualNP.Outside.L_meta_141153_aux.basis, by decide, ?_⟩
  decide +kernel
