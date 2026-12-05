import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157200_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157200_aux

theorem PEqualNP.Outside.L_meta_157200 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967542331515040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157200_aux.witness, PEqualNP.Outside.L_meta_157200_aux.basis, by decide, ?_⟩
  decide +kernel
