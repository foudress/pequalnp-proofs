import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149134_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149134_aux

theorem PEqualNP.Outside.L_meta_149134 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909327750915948544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149134_aux.witness, PEqualNP.Outside.L_meta_149134_aux.basis, by decide, ?_⟩
  decide +kernel
