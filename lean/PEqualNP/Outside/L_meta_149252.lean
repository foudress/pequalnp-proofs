import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149252_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149252_aux

theorem PEqualNP.Outside.L_meta_149252 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967953574641856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_149252_aux.witness, PEqualNP.Outside.L_meta_149252_aux.basis, by decide, ?_⟩
  decide +kernel
