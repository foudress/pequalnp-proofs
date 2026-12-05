import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149229_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149229_aux

theorem PEqualNP.Outside.L_meta_149229 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072301758136451072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149229_aux.witness, PEqualNP.Outside.L_meta_149229_aux.basis, by decide, ?_⟩
  decide +kernel
