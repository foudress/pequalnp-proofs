import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149357_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149357_aux

theorem PEqualNP.Outside.L_meta_149357 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389217767064838176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149357_aux.witness, PEqualNP.Outside.L_meta_149357_aux.basis, by decide, ?_⟩
  decide +kernel
