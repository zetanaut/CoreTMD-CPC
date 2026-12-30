from coretmd.assembly import Slot, Plan, Value
slot = Slot("u", "x,b", "pdf_7",
            "LO", "U", "fit_7")
plan = Plan(slot, 2, 3)
g = Value(slot, "1/2")
f = plan.assemble(g)
