import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159360_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159360_aux

theorem PEqualNP.Outside.L_meta_159360 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17650737258907829252 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159360_aux.witness, PEqualNP.Outside.L_meta_159360_aux.basis, by decide, ?_⟩
  decide +kernel
