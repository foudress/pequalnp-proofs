import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151418_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151418_aux

theorem PEqualNP.Outside.L_meta_151418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446500132451983872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151418_aux.witness, PEqualNP.Outside.L_meta_151418_aux.basis, by decide, ?_⟩
  decide +kernel
