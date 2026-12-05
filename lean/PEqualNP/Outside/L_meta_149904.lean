import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149904_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149904_aux

theorem PEqualNP.Outside.L_meta_149904 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12285969866803904512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149904_aux.witness, PEqualNP.Outside.L_meta_149904_aux.basis, by decide, ?_⟩
  decide +kernel
