import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150844_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150844_aux

theorem PEqualNP.Outside.L_meta_150844 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709547568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150844_aux.witness, PEqualNP.Outside.L_meta_150844_aux.basis, by decide, ?_⟩
  decide +kernel
