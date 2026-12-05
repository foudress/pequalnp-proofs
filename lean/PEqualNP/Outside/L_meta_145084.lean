import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145084_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145084_aux

theorem PEqualNP.Outside.L_meta_145084 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814472422179 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145084_aux.witness, PEqualNP.Outside.L_meta_145084_aux.basis, by decide, ?_⟩
  decide +kernel
